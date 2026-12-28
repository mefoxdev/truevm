/* TrueVM C API.
 *
 * Rules that hold everywhere:
 *  - Functions returning TvmStatus write their result only on TVM_OK.
 *  - `err` may be NULL. Otherwise it receives NULL on success, or a message to
 *    release with tvm_string_free. There is no global "last error", so the API
 *    is safe with runtimes that move work between threads.
 *  - Every _free function accepts NULL.
 *  - Different instances are independent. One instance must not be used from
 *    two threads at once; tvm_call reports TVM_E_BUSY if that happens.
 *
 * License: AGPL-3.0-or-later with the TrueVM embedding exception. Changes to
 * TrueVM stay open; the program you link it into is yours.
 */
#ifndef TRUEVM_H
#define TRUEVM_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Changes whenever this header changes incompatibly. */
#define TVM_ABI_VERSION 1
uint32_t tvm_abi_version(void);

typedef struct TvmModule TvmModule;     /* compiled code, immutable */
typedef struct TvmHost TvmHost;         /* functions granted to a script */
typedef struct TvmInstance TvmInstance; /* a module ready to run */

typedef enum TvmStatus {
    TVM_OK = 0,

    /* Nothing ran. */
    TVM_E_ARGUMENT = 1,    /* NULL, invalid UTF-8, a malformed signature, or the function takes an array */
    TVM_E_COMPILE = 2,     /* the source has an error; the message starts with line:column */
    TVM_E_BYTECODE = 3,    /* damaged or unsafe bytecode */
    TVM_E_LINK = 4,        /* the script wants something the host did not grant */
    TVM_E_BUSY = 5,        /* the instance is already running */
    TVM_E_NO_FUNCTION = 6, /* no function with this name */
    TVM_E_ARG_COUNT = 7,   /* wrong number of arguments */

    /* The script was stopped. The instance can be called again. */
    TVM_TRAP_FUEL = 100,
    TVM_TRAP_STACK = 101,
    TVM_TRAP_DIVISION = 102,
    TVM_TRAP_RANGE = 103,    /* a failed check, a value outside its declared type, or a bad array index */
    TVM_TRAP_REQUIRES = 104, /* the arguments break the function's `requires` */
    TVM_TRAP_HOST = 105      /* a host function returned non-zero */
} TvmStatus;

void tvm_string_free(char *s);
void tvm_bytes_free(uint8_t *bytes, size_t len);

/* --- Modules --- */

/* Compiles source text (UTF-8, need not end in NUL). Absent from libraries
 * built without the `compiler` feature. */
TvmStatus tvm_compile(const char *src, size_t len, TvmModule **out, char **err);

/* Loads and verifies bytecode. The bytes may come from anywhere. */
TvmStatus tvm_module_load(const uint8_t *bytes, size_t len, TvmModule **out, char **err);

/* Serializes a module. Release the result with tvm_bytes_free. */
uint8_t *tvm_module_save(const TvmModule *m, size_t *len);

void tvm_module_free(TvmModule *m);

/* Signature number i, such as "int13:add int12 int12", or NULL past the end.
 * Exports are functions the host can call, imports are functions the script
 * wants from the host. Release with tvm_string_free. */
char *tvm_module_export(const TvmModule *m, size_t i);
char *tvm_module_import(const TvmModule *m, size_t i);

/* --- Host functions --- */

/* Returns 0 on success; anything else stops the script with TVM_TRAP_HOST.
 * Bools are 0 and 1. `args` is valid only during the call. Must not unwind
 * (no C++ exceptions, no longjmp) and must not call into the same instance. */
typedef int32_t (*TvmHostFn)(void *user, const int64_t *args, size_t nargs, int64_t *result);

TvmHost *tvm_host_new(void);

/* `sig` is what the script writes in `extern`: "uint8:health int16:id".
 * `user` is passed to `fn` as is and must outlive the instance. */
TvmStatus tvm_host_grant(TvmHost *host, const char *sig, TvmHostFn fn, void *user, char **err);

/* Only for a host that was never given to tvm_instance_new. */
void tvm_host_free(TvmHost *host);

/* --- Instances --- */

typedef struct TvmLimits {
    uint64_t fuel; /* upper bound on instructions per call */
    size_t stack;  /* 8-byte slots */
    size_t depth;  /* nested calls */
} TvmLimits;

TvmLimits tvm_default_limits(void);

/* Links a module with a host. Takes ownership of `host` even on failure; NULL
 * grants nothing. The module can be freed or reused afterwards. `limits` may
 * be NULL for the defaults. */
TvmStatus tvm_instance_new(const TvmModule *m, TvmHost *host, const TvmLimits *limits,
                           TvmInstance **out, char **err);

/* Calls a function by name. `result` may be NULL; nil gives 0. */
TvmStatus tvm_call(TvmInstance *vm, const char *name, const int64_t *args, size_t nargs,
                   int64_t *result, char **err);

/* Fuel spent by the last call. */
uint64_t tvm_fuel_used(const TvmInstance *vm);

/* Not from inside a host function of the same instance. */
void tvm_instance_free(TvmInstance *vm);

#ifdef __cplusplus
}
#endif
#endif
