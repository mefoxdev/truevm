#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "truevm.h"

static void poison(TvmInstance *vm, uint8_t *hp, size_t n, int64_t dose) {
    TvmArg args[] = {
        {.kind = TVM_UINT8_ARRAY, .data = hp, .len = n},
        {.kind = TVM_NUMBER, .number = dose},
    };
    int64_t alive;
    char *err;
    if (tvm_call_with(vm, "poison", args, 2, &alive, &err) == TVM_OK) {
        printf("alive: %" PRId64 ", hp:", alive);
    } else {
        /* The script was stopped: hp holds what it held before the call. */
        printf("%s, hp:", err);
        tvm_string_free(err);
    }
    for (size_t i = 0; i < n; i++) printf(" %d", hp[i]);
    printf("\n");
}

int main(void) {
    char src[4096], *err = NULL;
    FILE *f = fopen("examples/embed/poison.tl", "rb");
    if (!f) return 1;
    size_t len = fread(src, 1, sizeof src, f);
    fclose(f);

    TvmModule *module = NULL;
    TvmInstance *vm = NULL;
    if (tvm_compile(src, len, &module, &err) != TVM_OK ||
        tvm_instance_new(module, NULL, NULL, &vm, &err) != TVM_OK) {
        fprintf(stderr, "%s\n", err);
        tvm_string_free(err);
        tvm_module_free(module);
        return 1;
    }
    tvm_module_free(module);

    uint8_t hp[] = {100, 30, 55, 8};
    poison(vm, hp, 4, 30);
    poison(vm, hp, 4, 30);
    hp[2] = 101; /* the script was promised 0..100 */
    poison(vm, hp, 4, 30);
    tvm_instance_free(vm);
    return 0;
}
