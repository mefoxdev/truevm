#include <stdio.h>
#include <string.h>
#include "truevm.h"

/* The game's side: shows one line. The text does not end in NUL. */
static int32_t show(void *user, const TvmArg *args, size_t nargs, int64_t *result) {
    (void)user, (void)nargs, (void)result;
    printf("%.*s\n", (int)args[0].len, (const char *)args[0].data);
    return 0;
}

int main(void) {
    char src[4096], *err = NULL;
    FILE *f = fopen("examples/embed/message.tl", "rb");
    if (!f) return 1;
    size_t len = fread(src, 1, sizeof src, f);
    fclose(f);

    TvmModule *module = NULL;
    TvmInstance *vm = NULL;
    TvmHost *host = tvm_host_new();
    if (tvm_host_grant_with(host, "nil:show str:text", show, NULL, &err) != TVM_OK) {
        tvm_host_free(host);
        goto fail;
    }
    if (tvm_compile(src, len, &module, &err) != TVM_OK) {
        tvm_host_free(host);
        goto fail;
    }
    TvmStatus s = tvm_instance_new(module, host, NULL, &vm, &err);
    tvm_module_free(module);
    if (s != TVM_OK) goto fail;

    /* Text for the script. */
    char player[] = "Лиса";
    TvmArg args[] = {
        {.kind = TVM_UINT8_ARRAY, .data = player, .len = strlen(player)},
        {.kind = TVM_NUMBER, .number = 1},
        {.kind = TVM_NUMBER, .number = 250},
    };
    if (tvm_call_with(vm, "found", args, 3, NULL, &err) != TVM_OK) goto fail;

    /* Text from the script. */
    int64_t item = 7;
    if (tvm_call(vm, "item-name", &item, 1, NULL, &err) != TVM_OK) goto fail;
    TvmArg name;
    tvm_result(vm, &name);
    printf("%.*s\n", (int)name.len, (const char *)name.data);

    tvm_instance_free(vm);
    return 0;

fail:
    fprintf(stderr, "%s\n", err);
    tvm_string_free(err);
    tvm_instance_free(vm);
    return 1;
}
