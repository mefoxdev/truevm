#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include "truevm.h"

/* The shop's side: one function the script may call. */
static int32_t stock(void *user, const int64_t *args, size_t nargs, int64_t *result) {
    const uint32_t *warehouse = user;
    (void)nargs; /* the VM has already checked the count and the types */
    if (args[0] >= 3) return 1; /* no such item: stop the script */
    *result = warehouse[args[0]];
    return 0;
}

static char *read_file(const char *path, size_t *len) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    char *buf = malloc(1 << 16);
    *len = buf ? fread(buf, 1, 1 << 16, f) : 0;
    fclose(f);
    return buf;
}

static void show_price(TvmInstance *vm, int64_t base, int64_t item) {
    int64_t args[] = {base, item}, price;
    char *err;
    TvmStatus s = tvm_call(vm, "price", args, 2, &price, &err);
    if (s == TVM_OK) {
        printf("price(%" PRId64 ", %" PRId64 ") = %" PRId64 "\n", base, item, price);
    } else {
        printf("price(%" PRId64 ", %" PRId64 "): %s\n", base, item, err);
        tvm_string_free(err);
    }
}

int main(int argc, char **argv) {
    uint32_t warehouse[3] = {5, 500, 100};
    size_t len = 0;
    char *src = read_file(argc > 1 ? argv[1] : "examples/embed/price.tl", &len);
    if (!src) return 1;

    TvmModule *module = NULL;
    TvmInstance *vm = NULL;
    char *err = NULL;

    /* 1. Source text to a module. */
    TvmStatus s = tvm_compile(src, len, &module, &err);
    free(src);
    if (s != TVM_OK) goto fail;

    /* 2. What the script may do, and how long it may run. */
    TvmHost *host = tvm_host_new();
    s = tvm_host_grant(host, "uint32:stock uint16:item", stock, warehouse, &err);
    if (s != TVM_OK) {
        tvm_host_free(host);
        goto fail;
    }
    TvmLimits limits = tvm_default_limits();
    limits.fuel = 10000;

    /* 3. An instance. It owns the host from here on. */
    s = tvm_instance_new(module, host, &limits, &vm, &err);
    if (s != TVM_OK) goto fail;

    /* 4. Calls. */
    show_price(vm, 200, 0);
    show_price(vm, 200, 1);
    show_price(vm, 0, 1);
    show_price(vm, 200, 9);

    tvm_instance_free(vm);
    tvm_module_free(module);
    return 0;

fail:
    fprintf(stderr, "%s\n", err);
    tvm_string_free(err);
    tvm_module_free(module);
    return 1;
}
