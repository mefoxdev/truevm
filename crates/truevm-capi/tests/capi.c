/* Exercises the C API, misuse included. Build with -fsanitize=address. */
#include <assert.h>
#include <pthread.h>
#include <stdio.h>
#include <string.h>
#include "truevm.h"

static TvmModule *compile(const char *src) {
    TvmModule *m = NULL;
    char *err;
    TvmStatus s = tvm_compile(src, strlen(src), &m, &err);
    if (s != TVM_OK) {
        fprintf(stderr, "%s\n", err);
        assert(0);
    }
    assert(err == NULL);
    return m;
}

static void expect(TvmStatus got, TvmStatus want, char *err, const char *needle) {
    if (got != want || !err || !strstr(err, needle)) {
        fprintf(stderr, "status %d, wanted %d; message: %s\n", got, want, err ? err : "NULL");
        assert(0);
    }
    tvm_string_free(err);
}

static int32_t add_user(void *user, const int64_t *args, size_t n, int64_t *result) {
    assert(n == 1);
    *result = args[0] + *(int *)user;
    return 0;
}

static int32_t reenter(void *user, const int64_t *args, size_t n, int64_t *result) {
    (void)args, (void)n;
    *result = tvm_call(*(TvmInstance **)user, "f", NULL, 0, NULL, NULL);
    return 0;
}

static void *spin(void *vm) {
    return (void *)(intptr_t)tvm_call(vm, "spin", NULL, 0, NULL, NULL);
}

/* Sums any array and negates a small one. `late` changes the array first and
 * then never ends. */
static const char *ARRAYS =
    "(fn:sum int64[]:xs (let (int64:s 0) (for i 0 (len xs) (set s (wrap:int64 (+ s (at xs i))))) s))"
    "(fn:fill int64[]:xs int64:v (for i 0 (len xs) (set (at xs i) v)))"
    "(fn:late int8[4]:xs (set (at xs 0) 9) (while true 1))"
    "(fn:bits bool[]:xs (if (> (len xs) 0) (at xs 0) false))"
    "(fn:both uint8[2]:a uint8[2]:b (set (at a 0) 1) (set (at b 0) 2))";

static TvmArg array(TvmKind kind, const void *data, size_t len) {
    return (TvmArg){.kind = kind, .data = (void *)(uintptr_t)data, .len = len};
}

static TvmArg number(int64_t n) { return (TvmArg){.kind = TVM_NUMBER, .number = n}; }

#define FILL(kind, type, value)                                                                   \
    do {                                                                                          \
        type xs[70];                                                                              \
        memset(xs, 0, sizeof xs);                                                                 \
        TvmArg args[] = {array(kind, xs + 1, 68), number(value)};                                 \
        assert(tvm_call_with(vm, "fill", args, 2, NULL, NULL) == TVM_OK);                         \
        for (int i = 1; i < 69; i++) assert(xs[i] == (type)(value));                              \
        assert(xs[0] == 0 && xs[69] == 0);                                                        \
    } while (0)

static void test_arrays(void) {
    char *err;
    int64_t out;
    TvmInstance *vm;
    TvmLimits limits = tvm_default_limits();
    limits.fuel = 10000;
    TvmModule *m = compile(ARRAYS);
    assert(tvm_instance_new(m, NULL, &limits, &vm, NULL) == TVM_OK);
    tvm_module_free(m);

    /* An array that is only read may lie in read-only memory. */
    static const int16_t fixed[3] = {-5, 7, 300};
    TvmArg a = array(TVM_INT16_ARRAY, fixed, 3);
    assert(tvm_call_with(vm, "sum", &a, 1, &out, &err) == TVM_OK && out == 302 && !err);
    a = array(TVM_INT16_ARRAY, NULL, 0);
    assert(tvm_call_with(vm, "sum", &a, 1, &out, &err) == TVM_OK && out == 0);

    FILL(TVM_BOOL_ARRAY, uint8_t, 1);
    FILL(TVM_INT8_ARRAY, int8_t, -128);
    FILL(TVM_UINT8_ARRAY, uint8_t, 255);
    FILL(TVM_INT16_ARRAY, int16_t, -32768);
    FILL(TVM_UINT16_ARRAY, uint16_t, 65535);
    FILL(TVM_INT32_ARRAY, int32_t, INT32_MIN);
    FILL(TVM_UINT32_ARRAY, uint32_t, UINT32_MAX);
    FILL(TVM_INT64_ARRAY, int64_t, INT64_MIN);

    /* Neither alignment nor a repeated array may upset the library. */
    char raw[13] = {0};
    TvmArg odd[] = {array(TVM_INT32_ARRAY, raw + 1, 3), number(-2)};
    assert(tvm_call_with(vm, "fill", odd, 2, NULL, NULL) == TVM_OK);
    int32_t last;
    memcpy(&last, raw + 9, 4);
    assert(last == -2 && raw[0] == 0);
    uint8_t pair[2] = {0, 0};
    TvmArg twice[] = {array(TVM_UINT8_ARRAY, pair, 2), array(TVM_UINT8_ARRAY, pair, 2)};
    assert(tvm_call_with(vm, "both", twice, 2, NULL, NULL) == TVM_OK && pair[0] == 2);

    /* After any failure the array is as it was. */
    int8_t xs[4] = {1, 2, 3, 4};
    a = array(TVM_INT8_ARRAY, xs, 4);
    expect(tvm_call_with(vm, "late", &a, 1, NULL, &err), TVM_TRAP_FUEL, err, "fuel");
    TvmArg wide[] = {a, number(128)};
    expect(tvm_call_with(vm, "fill", wide, 2, NULL, &err), TVM_TRAP_RANGE, err, "128");
    assert(xs[0] == 1 && xs[3] == 4);
    const uint8_t two = 2;
    a = array(TVM_BOOL_ARRAY, &two, 1);
    expect(tvm_call_with(vm, "bits", &a, 1, NULL, &err), TVM_TRAP_RANGE, err, "2");

    /* Misuse. */
    a = array(TVM_INT8_ARRAY, xs, 3);
    expect(tvm_call_with(vm, "late", &a, 1, NULL, &err), TVM_E_ARGUMENT, err, "must be int8[4], but it is an array of 3");
    a = number(0);
    expect(tvm_call_with(vm, "late", &a, 1, NULL, &err), TVM_E_ARGUMENT, err, "it is a number");
    expect(tvm_call(vm, "late", &a.number, 1, NULL, &err), TVM_E_ARGUMENT, err, "it is a number");
    a = array(TVM_INT8_ARRAY, NULL, 4);
    expect(tvm_call_with(vm, "late", &a, 1, NULL, &err), TVM_E_ARGUMENT, err, "NULL");
    a = array((TvmKind)9, xs, 4);
    expect(tvm_call_with(vm, "late", &a, 1, NULL, &err), TVM_E_ARGUMENT, err, "unknown kind");
    expect(tvm_call_with(vm, "late", NULL, 1, NULL, &err), TVM_E_ARGUMENT, err, "NULL");
    tvm_instance_free(vm);
}

int main(void) {
    test_arrays();
    char *err;
    int64_t out = -1;
    assert(tvm_abi_version() == TVM_ABI_VERSION);

    /* Signatures, save and load. */
    TvmModule *m = compile("(extern int9:inc int8:x) (fn:f int8:a (requires (> a 0)) (inc a))");
    char *sig = tvm_module_export(m, 0);
    assert(strcmp(sig, "int9:f int8") == 0);
    tvm_string_free(sig);
    assert(tvm_module_export(m, 1) == NULL); /* the guard is hidden */
    sig = tvm_module_import(m, 0);
    assert(strcmp(sig, "int9:inc int8") == 0);
    tvm_string_free(sig);
    assert(tvm_module_import(m, 1) == NULL);
    size_t len;
    uint8_t *bytes = tvm_module_save(m, &len);
    TvmModule *again = NULL;
    assert(tvm_module_load(bytes, len, &again, NULL) == TVM_OK);
    expect(tvm_module_load(bytes, len - 1, &again, &err), TVM_E_BYTECODE, err, "truncated");
    tvm_bytes_free(bytes, len);
    tvm_module_free(m);

    /* Linking. The host is consumed whether or not it works. */
    TvmInstance *vm = NULL;
    expect(tvm_instance_new(again, tvm_host_new(), NULL, &vm, &err), TVM_E_LINK, err, "did not grant inc");
    int seven = 7;
    TvmHost *h = tvm_host_new();
    assert(tvm_host_grant(h, "int8:inc int8", add_user, &seven, NULL) == TVM_OK);
    expect(tvm_host_grant(h, "int8:inc int8", add_user, &seven, &err), TVM_E_ARGUMENT, err, "already granted");
    expect(tvm_host_grant(h, "int:x", add_user, &seven, &err), TVM_E_ARGUMENT, err, "needs a size");
    expect(tvm_instance_new(again, h, NULL, &vm, &err), TVM_E_LINK, err, "but the host grants");
    h = tvm_host_new();
    assert(tvm_host_grant(h, "int9:inc int8:x", add_user, &seven, NULL) == TVM_OK);
    assert(tvm_instance_new(again, h, NULL, &vm, &err) == TVM_OK && !err);
    tvm_module_free(again); /* the instance does not need it */

    /* Calls. */
    int64_t a = 5;
    assert(tvm_call(vm, "f", &a, 1, &out, &err) == TVM_OK && out == 12 && !err);
    assert(tvm_fuel_used(vm) > 0);
    out = -1;
    a = -1;
    expect(tvm_call(vm, "f", &a, 1, &out, &err), TVM_TRAP_REQUIRES, err, "requires of f");
    a = 128;
    expect(tvm_call(vm, "f", &a, 1, &out, &err), TVM_TRAP_RANGE, err, "128");
    expect(tvm_call(vm, "f", NULL, 0, &out, &err), TVM_E_ARG_COUNT, err, "expected 1");
    expect(tvm_call(vm, "g", NULL, 0, &out, &err), TVM_E_NO_FUNCTION, err, "g");
    assert(out == -1);
    tvm_instance_free(vm);

    /* Compile errors, including text that is not a C string. */
    TvmModule *none = NULL;
    expect(tvm_compile("(+ 1 x)", 7, &none, &err), TVM_E_COMPILE, err, "1:6: unknown name x");
    expect(tvm_compile("\0", 1, &none, &err), TVM_E_COMPILE, err, "unknown name");
    expect(tvm_compile("\xff", 1, &none, &err), TVM_E_ARGUMENT, err, "UTF-8");
    assert(none == NULL);

    /* A host function calling back into its own instance. */
    m = compile("(extern int8:again) (fn:f (again)) (fn:spin (while true 1))");
    TvmInstance *self = NULL;
    h = tvm_host_new();
    tvm_host_grant(h, "int8:again", reenter, &self, NULL);
    TvmLimits limits = tvm_default_limits();
    limits.fuel = 200000000;
    assert(tvm_instance_new(m, h, &limits, &self, NULL) == TVM_OK);
    assert(tvm_call(self, "f", NULL, 0, &out, NULL) == TVM_OK && out == TVM_E_BUSY);

    /* Two threads on one instance: exactly one runs, the other is refused. */
    pthread_t t[2];
    void *r[2];
    for (int i = 0; i < 2; i++) pthread_create(&t[i], NULL, spin, self);
    for (int i = 0; i < 2; i++) pthread_join(t[i], &r[i]);
    intptr_t x = (intptr_t)r[0], y = (intptr_t)r[1];
    assert((x == TVM_TRAP_FUEL && y == TVM_E_BUSY) || (y == TVM_TRAP_FUEL && x == TVM_E_BUSY));
    assert(tvm_call(self, "f", NULL, 0, &out, NULL) == TVM_OK);
    tvm_instance_free(self);
    tvm_module_free(m);

    /* NULL everywhere. */
    tvm_string_free(NULL);
    tvm_bytes_free(NULL, 0);
    tvm_module_free(NULL);
    tvm_host_free(NULL);
    tvm_host_free(tvm_host_new());
    tvm_instance_free(NULL);
    assert(tvm_module_export(NULL, 0) == NULL && tvm_module_save(NULL, &len) == NULL);
    expect(tvm_compile("", 0, NULL, &err), TVM_E_ARGUMENT, err, "NULL");
    expect(tvm_module_load(NULL, 5, &none, &err), TVM_E_ARGUMENT, err, "NULL");
    expect(tvm_host_grant(NULL, "nil:f", add_user, NULL, &err), TVM_E_ARGUMENT, err, "NULL");
    expect(tvm_instance_new(NULL, tvm_host_new(), NULL, &vm, &err), TVM_E_ARGUMENT, err, "NULL");
    expect(tvm_call(NULL, "f", NULL, 0, NULL, &err), TVM_E_ARGUMENT, err, "NULL");
    puts("C API ok");
    return 0;
}
