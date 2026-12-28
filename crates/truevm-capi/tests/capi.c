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

int main(void) {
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
    TvmModule *arrays = compile("(fn:first int8[2]:xs (at xs 0))");
    sig = tvm_module_export(arrays, 0);
    assert(strcmp(sig, "int8:first int8[2]") == 0);
    tvm_string_free(sig);
    TvmInstance *with_array;
    assert(tvm_instance_new(arrays, NULL, NULL, &with_array, NULL) == TVM_OK);
    a = 0;
    expect(tvm_call(with_array, "first", &a, 1, &out, &err), TVM_E_ARGUMENT, err, "takes an array");
    tvm_instance_free(with_array);
    tvm_module_free(arrays);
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
