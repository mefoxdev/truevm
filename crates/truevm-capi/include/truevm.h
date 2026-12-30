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
 * License: BSD-2-Clause.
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
    TVM_E_ARGUMENT = 1,    /* NULL, invalid UTF-8, a malformed signature, or an array
                              of the wrong length or in place of a number */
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
 * If a type is a struct, its declaration follows, exactly as in the script:
 * "nil:save player:p (struct:player str[..16]:name uint16:coins)".
 * `user` is passed to `fn` as is and must outlive the instance. */
TvmStatus tvm_host_grant(TvmHost *host, const char *sig, TvmHostFn fn, void *user, char **err);

/* What a TvmArg holds: a number, or an array with elements of the given C type.
 * TVM_BOOL_ARRAY means one byte per element, 0 or 1. */
typedef enum TvmKind {
    TVM_NUMBER = 0,
    TVM_BOOL_ARRAY = 1,
    TVM_INT8_ARRAY = 2,
    TVM_UINT8_ARRAY = 3,
    TVM_INT16_ARRAY = 4,
    TVM_UINT16_ARRAY = 5,
    TVM_INT32_ARRAY = 6,
    TVM_UINT32_ARRAY = 7,
    TVM_INT64_ARRAY = 8
} TvmKind;

/* A struct of the script, or an array of them, is a TVM_INT64_ARRAY of its slots, so
 * a C struct can mirror it (on little-endian machines):
 *   a number or a bool   int64_t
 *   str[..n]             int64_t with the length, then char[n], n rounded up to 8
 *   T[n]                 its elements, rounded up to 8 bytes; types smaller than a
 *                        byte are packed: a bool[n] has 1 bit for each
 * `len` is the size in 8-byte slots. Every field is checked against its type. */
typedef struct TvmArg {
    int32_t kind;   /* TvmKind */
    int64_t number; /* for TVM_NUMBER */
    void *data;     /* for arrays: the first element */
    size_t len;     /* for arrays: how many elements */
} TvmArg;

/* The same for functions that take arrays or text: "nil:show str:text".
 *
 * The arrays are copies, valid only during the call; writing to them changes
 * nothing. Their elements have the smallest C type that holds the script's type,
 * unsigned if that has no negative numbers: `str` and `uint8[]` give
 * TVM_UINT8_ARRAY. Text does not end in NUL and need not be valid UTF-8. */
typedef int32_t (*TvmHostFnWith)(void *user, const TvmArg *args, size_t nargs, int64_t *result);
TvmStatus tvm_host_grant_with(TvmHost *host, const char *sig, TvmHostFnWith fn, void *user,
                              char **err);

/* Only for a host that was never given to tvm_instance_new. */
void tvm_host_free(TvmHost *host);

/* --- Instances --- */

typedef struct TvmLimits {
    uint64_t fuel; /* upper bound on instructions per call */
    size_t stack;  /* 8-byte slots, for variables and arrays */
    size_t depth;  /* nested calls */
} TvmLimits;

TvmLimits tvm_default_limits(void);

/* Links a module with a host. Takes ownership of `host` even on failure; NULL
 * grants nothing. The module can be freed or reused afterwards. `limits` may
 * be NULL for the defaults. */
TvmStatus tvm_instance_new(const TvmModule *m, TvmHost *host, const TvmLimits *limits,
                           TvmInstance **out, char **err);

/* Calls a function by name. `result` may be NULL; nil gives 0, an array gives its
 * length, see tvm_result. */
TvmStatus tvm_call(TvmInstance *vm, const char *name, const int64_t *args, size_t nargs,
                   int64_t *result, char **err);

/* tvm_call for functions that take arrays.
 *
 * The script works on a copy that is erased when the call ends. On TVM_OK the
 * changes are written back to `data`; an array the script did not change is not
 * written to, so it may be const. On any other status every array is exactly as
 * it was. Every element is checked on the way in and on the way out, against the
 * type in the script and the type in `kind`.
 *
 * The copies take room on the instance's stack, see TvmLimits. Do not touch the
 * arrays while the call runs. */
TvmStatus tvm_call_with(TvmInstance *vm, const char *name, const TvmArg *args, size_t nargs,
                        int64_t *result, char **err);

/* The array that the last call returned, with elements chosen as for TvmHostFnWith.
 * If it returned anything else or failed, `len` is 0. The memory belongs to the
 * instance and is valid until the next tvm_call, tvm_call_with or tvm_result. */
void tvm_result(const TvmInstance *vm, TvmArg *out);

/* Fuel spent by the last call. */
uint64_t tvm_fuel_used(const TvmInstance *vm);

/* Not from inside a host function of the same instance. */
void tvm_instance_free(TvmInstance *vm);

#ifdef __cplusplus
}
#endif
#endif
