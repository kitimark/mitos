module

public import Ir.Rows.Basic

public section

/-!
# What the library of C does

Arguments count from 0. What one piece of memory gets from another one, such as by `memcpy`, is in the steps of the reader, since it knows the types there.
A row of a function that only reads and writes numbers and texts says that it calls nothing and keeps nothing.
-/

namespace Ir.Rows.C
open Ir.Rows

instance : Coe Own At := ⟨.own⟩
abbrev a (i : Nat) : At := .arg i
abbrev l (s : String) : Own := .its s
abbrev v (s : String) : At := .own (.its s)
abbrev out : Own := .out 0
def row (f : String) (body : List Do) : Row := { callee := f, word := f, body }
def run (f : At) (args : List At := []) (outs : List Own := []) : Do := .call f args outs
/-- What the library keeps under this name, until `later` runs it. -/
def keep (name : String) (f : At) : List Do := [.shared (l "kept") name, .store (v "kept") (.fix " f") f]
def later (name : String) (args : List At) : List Do := [.shared (l "kept") name, .load (l "f") (v "kept") (.fix " f"), run (v "f") args]

/-- What a thread gave, at the address in this argument. The reader writes `@0` for the first place of an object. -/
def result (i : Nat) : List Do := [.shared (l "done") "threads", .load (l "r") (v "done") (.fix " result"), .store (a i) (.fix "@0") (v "r")]

/-- The library has it. What comes out of a place that the library wrote can be it: the address of a field has no object here, so no row can store there. -/
def hand (x : At) : List Do := [.foreign (l "library"), .store (v "library") (.fix "") x]

def calls : List Row :=
  [row "qsort" [run (a 3) [a 0, a 0]], row "qsort_r" [run (a 3) [a 0, a 0, a 4]], row "bsearch" [run (a 4) [a 0, a 1], .put out (a 1)], row "lfind" [run (a 4) [a 0, a 1], .put out (a 1)], row "lsearch" [run (a 4) [a 0, a 1], .put out (a 1), .put out (a 0)],
   -- A thread gives its result to who waits for it.
   row "pthread_create" ([run (a 2) [a 3] [l "r"], .shared (l "done") "threads", .store (v "done") (.fix " result") (v "r")] ++ hand (v "r")), row "pthread_join" (result 1), row "pthread_exit" ([.shared (l "done") "threads", .store (v "done") (.fix " result") (a 0)] ++ hand (a 0)), row "thrd_create" [run (a 1) [a 2]],
   row "pthread_once" [run (a 1)], row "call_once" [run (a 1)], row "pthread_atfork" [run (a 0), run (a 1), run (a 2)],
   -- At the end of a thread or of the program, or when a signal comes. Nobody knows when, so it is here.
   row "pthread_key_create" [.shared (l "key") "thread keys", .load (l "x") (v "key") (.fix " value"), run (a 1) [v "x"]], row "pthread_setspecific" [.shared (l "key") "thread keys", .store (v "key") (.fix " value") (a 1)],
   row "pthread_getspecific" [.shared (l "key") "thread keys", .load out (v "key") (.fix " value")],
   row "signal" ([.shared (l "old") "signals", .load out (v "old") (.fix " f"), run (a 1)] ++ keep "signals" (a 1)), row "raise" (later "signals" []),
   row "atexit" (run (a 0) :: keep "exit" (a 0)), row "at_quick_exit" [run (a 0)], row "on_exit" [run (a 0) [a 1, a 1]], row "__cxa_atexit" [run (a 0) [a 1]], row "exit" (later "exit" []),
   row "ftw" [run (a 1)], row "nftw" [run (a 1)], row "scandir" [run (a 2), run (a 3)], row "twalk" [run (a 1)], row "tdestroy" [run (a 1)]]

/-- They call nothing and keep nothing: they take only numbers, texts, and structs of the library with no pointer to code in them. -/
def calm : List String :=
  ["chdir", "chmod", "fchmod", "chown", "fchown", "lchown", "symlink", "link", "remove", "mkstemp", "mkstemp64", "mkdtemp", "fsync", "fdatasync", "flock", "lockf",
    "ftruncate64", "lseek64", "fseeko", "ftello", "truncate", "utime", "futimens", "utimensat", "umask", "stat64", "fstat64", "lstat64", "statfs", "statfs64",
    "fstatfs", "fstatfs64", "statvfs", "pathconf", "sysconf", "__sysconf", "getrusage", "getrlimit", "getrlimit64", "setrlimit", "setrlimit64", "getpriority",
    "setpriority", "getpagesize", "uname", "sysinfo", "gethostname", "fcntl64", "dup", "dup2", "dup3", "pipe", "pipe2", "socket", "socketpair", "bind", "listen",
    "accept", "accept4", "connect", "shutdown", "setsockopt", "getsockopt", "getsockname", "getpeername", "if_nametoindex", "if_indextoname", "inotify_init1",
    "inotify_add_watch", "inotify_rm_watch", "eventfd", "epoll_create", "epoll_create1", "clock_gettime", "clock_getres", "clock", "localtime_r", "gmtime_r", "mktime",
    "difftime", "kill", "killpg", "fork", "vfork", "setsid", "setuid", "setgid", "setgroups", "getuid", "geteuid", "getgid", "getegid", "getppid", "wait", "waitpid",
    "wait4", "waitid", "_exit", "_Exit", "mprotect", "madvise", "posix_madvise", "mlock", "munlock", "sched_yield", "sched_getcpu", "sched_getaffinity",
    "__sched_cpucount", "tcgetattr", "tcsetattr", "cfmakeraw", "ttyname_r", "sigemptyset", "sigfillset", "sigaddset", "sigdelset", "sigismember", "sigprocmask",
    "pthread_sigmask", "pthread_kill", "pthread_mutex_trylock", "pthread_mutexattr_init", "pthread_mutexattr_settype", "pthread_mutexattr_destroy",
    "pthread_rwlock_init", "pthread_rwlock_rdlock", "pthread_rwlock_tryrdlock", "pthread_rwlock_wrlock", "pthread_rwlock_trywrlock", "pthread_rwlock_unlock",
    "pthread_rwlock_destroy", "pthread_cond_timedwait", "pthread_condattr_init", "pthread_condattr_setclock", "pthread_condattr_destroy", "pthread_attr_init",
    "pthread_attr_destroy", "pthread_attr_setstacksize", "pthread_attr_setdetachstate", "pthread_barrier_init", "pthread_barrier_wait", "pthread_barrier_destroy",
    "pthread_equal", "pthread_setname_np", "pthread_getname_np", "pthread_setaffinity_np", "pthread_getaffinity_np", "pthread_setschedparam", "pthread_getschedparam",
    "sem_init", "sem_wait", "sem_trywait", "sem_timedwait", "sem_post", "sem_destroy", "sem_getvalue", "setenv", "unsetenv", "system", "strcoll", "strtof", "strtold",
    "strtoimax", "strtoumax", "wcslen", "wcscmp", "isalpha", "isdigit", "isalnum", "isspace", "isupper", "islower", "isxdigit", "ispunct", "isprint", "tolower",
    "toupper", "htons", "htonl", "ntohs", "ntohl", "random", "srandom", "arc4random", "getentropy", "getrandom", "sqrt", "cbrt", "pow", "exp", "exp2", "expm1", "log",
    "log2", "log10", "log1p", "sin", "cos", "tan", "asin", "acos", "atan", "atan2", "sinh", "cosh", "tanh", "asinh", "acosh", "atanh", "floor", "ceil", "round",
    "trunc", "fmod", "fmin", "fmax", "fabs", "hypot", "lround", "llround", "lrint", "rint", "nearbyint", "ldexp", "frexp", "modf", "scalbn", "sqrtf", "powf", "expf",
    "logf", "sinf", "cosf", "tanf", "floorf", "ceilf", "roundf", "truncf", "fmodf", "fabsf", "setbuf", "setvbuf", "clearerr", "fputs_unlocked", "getc_unlocked",
    "putc_unlocked", "ungetc", "__errno_location", "__ctype_b_loc", "__ctype_tolower_loc", "__ctype_toupper_loc", "__isoc23_strtol", "__isoc23_strtoul",
    "__isoc23_strtoll", "__isoc23_strtoull", "__isoc23_sscanf", "__isoc23_fscanf", "__printf_chk", "__fprintf_chk", "__sprintf_chk", "__snprintf_chk", "__vfprintf_chk",
    "__vsnprintf_chk", "__stack_chk_fail",
    -- jemalloc too, whose names begin with `je_`
    "open64", "openat", "creat", "closedir", "rewinddir", "dirfd", "ftello64", "fseeko64", "truncate64", "sync_file_range", "posix_fadvise", "posix_fadvise64",
    "posix_fallocate", "fallocate", "mkostemp", "mkostemp64", "inet_ntop", "inet_pton", "inet_addr", "inet_ntoa", "inet_aton", "getaddrinfo", "freeaddrinfo",
    "gai_strerror", "getnameinfo", "atoll", "ffs", "llrint", "llroundl", "regfree", "regerror", "globfree", "globfree64", "backtrace", "backtrace_symbols_fd",
    "execve", "execv", "execvp", "poll", "ppoll", "select", "pselect", "ctime_r", "asctime_r", "tzset", "setitimer", "timer_gettime", "timer_settime", "openlog",
    "closelog", "syslog", "clearenv", "pthread_setcancelstate", "pthread_setcanceltype", "pthread_attr_getstacksize", "sched_setaffinity",
    "__libc_current_sigrtmin", "__libc_current_sigrtmax", "malloc_usable_size", "je_malloc_usable_size", "je_free", "je_sdallocx", "je_dallocx", "je_nallocx",
    "je_sallocx", "je_free_with_usize", "regcomp", "regexec",
    "alarm", "getsid", "sched_get_priority_min", "sched_get_priority_max", "gnu_get_libc_version", "gnu_dev_makedev", "posix_spawn", "posix_spawnp",
    "posix_spawnattr_init", "posix_spawnattr_destroy", "posix_spawnattr_setflags", "posix_spawnattr_setsigmask", "posix_spawnattr_setsigdefault",
    "posix_spawn_file_actions_init", "posix_spawn_file_actions_destroy", "posix_spawn_file_actions_adddup2", "posix_spawn_file_actions_addopen",
    "posix_spawn_file_actions_addclose", "sendfile", "sendfile64", "openpty", "freeifaddrs", "putenv", "getchar", "strerror_r", "strsignal",
    "pthread_getattr_np", "pthread_key_delete", "mi_free", "mi_free_size", "logl", "nextafterf", "wmemset"]

/-- They call nothing that they get, and hand it to nobody. `write` and `read` are in `bytes`. -/
def quiet : List Row :=
  (["free", "memset", "memcmp", "strlen", "strnlen", "strcmp", "strncmp", "strcasecmp", "strncasecmp", "strspn", "strcspn", "strtol", "strtoul", "strtoll", "strtoull", "strtod", "strerror", "atoi", "atol", "atof", "getenv",
    "printf", "fprintf", "sprintf", "snprintf", "vprintf", "vfprintf", "vsprintf", "vsnprintf", "puts", "fputs", "fputc", "putc", "putchar", "perror", "fclose", "fgetc", "getc", "fseek", "ftell", "rewind", "fflush", "feof", "ferror", "fileno",
    "sscanf", "fscanf", "__isoc99_sscanf", "__isoc99_fscanf", "open", "close", "lseek", "stat", "fstat", "lstat", "access", "unlink", "mkdir", "rmdir", "rename", "readlink", "fcntl", "ftruncate", "munmap",
    "gettimeofday", "time", "strftime", "utimes", "abort", "__assert_fail", "pthread_mutex_init", "pthread_mutex_lock", "pthread_mutex_unlock", "pthread_mutex_destroy", "pthread_cond_init", "pthread_cond_wait", "pthread_cond_signal", "pthread_cond_broadcast",
    "pthread_cond_destroy", "pthread_detach", "pthread_self", "sleep", "usleep", "nanosleep", "abs", "labs", "rand", "srand", "isatty", "getpid", "fopen", "fopen64", "pclose",
    -- libuv
    "uv_os_free_group", "uv_os_free_passwd", "uv_freeaddrinfo"] ++ calm |>.map fun f => row f []) ++
  -- New memory, and the same memory at another place.
  (["mmap", "mmap64"].map fun f => row f [.make out "memory"]) ++ [row "mremap" [.put out (a 0)]] ++
  -- The reader knows a plain call of these. A program can also have them in a struct of functions, and then the row says it.
  (["malloc", "calloc", "aligned_alloc", "memalign", "valloc", "strdup", "strndup", "mi_malloc", "mi_calloc", "mi_zalloc", "mi_new", "mi_new_n", "opendir", "fdopendir", "readdir", "readdir64", "popen", "fdopen", "tmpfile", "tmpfile64", "getpwuid", "getpwnam", "getgrgid", "getgrnam", "localtime", "gmtime"].map fun f => row f [.make out "memory"]) ++ (["realloc", "reallocarray", "mi_realloc"].map fun f => row f [.make out "memory", .put out (a 0)]) ++
  -- They give back a place in what they got.
  (["strcpy", "strncpy", "strcat", "strncat", "strchr", "strrchr", "strstr", "strpbrk", "strtok", "memchr", "fgets", "getcwd"].map fun f => row f [.put out (a 0)])

/-- Bytes that go out of the program, and come back from a pipe or a file. What was in those that go can be in each place that others fill, and a file can also have bytes that nobody
here wrote. None of these runs anything. `writev` and the others with a list of buffers have no row, so what they give back stays open. -/
def bytes : List Row :=
  let io : Do := .shared (l "io") "bytes of files"
  let fill : List Do := [io, .load (l "came") (v "io") (.fix " bytes"), .dark (l "came") "it comes out of a file or a pipe"] ++ (List.range 8).map fun i => .put (.out (i + 1)) (v "came")
  ([("write", 1), ("pwrite", 1), ("pwrite64", 1), ("send", 1), ("sendto", 1), ("fwrite", 0), ("fwrite_unlocked", 0)].map fun (f, i) =>
    row f [io, .load (l "went") (a i) (.fix "[*]"), .store (v "io") (.fix " bytes") (v "went")]) ++
  (["read", "pread", "pread64", "recv", "recvfrom", "fread", "fread_unlocked"].map (row · fill))

/-- A few functions of Lean's runtime, for a program that Lean made C of (`src/runtime/object.cpp`, `thread.cpp`). To free an object or to mark it runs no code of the program but what
a class of objects from outside of Lean was given. In Lean's own repository the code is there, and no row is used. -/
def lean : List Row :=
  [row "lean_run_main" [run (a 0) [a 1, a 2] [out]], row "lean_register_external_class" (run (a 0) :: run (a 1) :: keep "external classes" (a 0) ++ keep "external classes" (a 1))] ++
  (["lean_dec_ref_cold", "lean_mark_persistent", "lean_mark_mt"].map fun f => row f (later "external classes" [a 0]))

/-! ### The library of C++

Most of it is in headers, as templates: containers, `std::function`, `std::visit`, the start of a thread. The reader has their steps, so they need no row. What is left is the
code of the library itself. -/

/-- How the names of these begin for the linker: strings, the start of the library's own buffers, exceptions and how they are thrown, sizes of hash tables, time and locale. They call
nothing of the program and keep nothing of it. Those that join the nodes of a tree or a list are not here, since what is in one node is found from another one then, and neither are
those that keep an exception. They stay code that nobody reads.
A row for the nodes was tried: of 332 open places in Lean's kernel and runtime it closes one. -/
def plain : List String :=
  ["_ZNSt7__cxx11", "_ZNKSt7__cxx11", "_ZNKRSt7__cxx11", "_ZNSs", "_ZNKSs", "_ZNSaI", "_ZStplI", "_ZSteqI", "_ZNSt13basic_filebuf", "_ZNKSt13basic_filebuf",
   "_ZNSt9exception", "_ZNKSt9exception", "_ZNSt11logic_error", "_ZNKSt11logic_error", "_ZNSt13runtime_error", "_ZNKSt13runtime_error", "_ZNSt12out_of_range", "_ZNSt16invalid_argument", "_ZNSt12length_error",
   "_ZNSt12domain_error", "_ZNSt8bad_cast", "_ZNSt9bad_alloc", "_ZSt16__throw", "_ZSt17__throw", "_ZSt18__throw", "_ZSt19__throw", "_ZSt20__throw", "_ZSt21__throw", "_ZSt24__throw", "_ZSt25__throw", "_ZSt28__throw",
   "_ZNKSt8__detail20_Prime_rehash_policy", "_ZNSt18condition_variable", "_ZNSt6chrono", "_ZNKSt6chrono", "_ZNSt6locale", "_ZNKSt6locale", "_ZNSt13random_device"]

/-- Each function of the streams has one name here, and so have those of `plain`. -/
def canon (t : String) : String :=
  let has (s : String) := (t.splitOn s).length > 1
  if !t.startsWith "_Z" then t else
  if ["basic_ostream", "basic_istream", "basic_iostream", "basic_ios", "NSo", "NSi", "NKSo", "NKSi", "RSo", "RSi"].any has then "std::stream"
  else if plain.any (t.startsWith ·) && !["basic_streambuf", "_M_start_thread", "__once_proxy", "register_callback"].any has then "std::plain" else t

#guard canon "_ZStlsISt11char_traitsIcEERSt13basic_ostreamIcT_ES5_c" == "std::stream" && canon "_ZNSolsEi" == "std::stream" && canon "_Znwm" == "_Znwm" && canon "qsort" == "qsort"
#guard canon "_ZNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEE9_M_appendEPKcm" == "std::plain" && canon "_ZSt20__throw_length_errorPKc" == "std::plain" && canon "_ZSt29_Rb_tree_insert_and_rebalancebPSt18_Rb_tree_node_baseS0_RS_" != "std::plain"

/-- A stream runs the methods of its buffer, and that can be one of the program. The numbers are the places in the table of `std::streambuf`, from `imbue` to `overflow`. Which buffer
a stream has is not followed, so each one of the program can be it. -/
def streams : List Row :=
  let T := "_ZTSSt15basic_streambufIcSt11char_traitsIcEE"
  [{ row "std::stream" (.foreign (l "lib") :: (List.range 12).map fun i => .method (.there ⟨"", s!"vptr {T}", s!"vptr {T}"⟩) s!"{T}+{16 + 8 * i}" [v "lib", v "lib", v "lib"] []) with more := true }]

/-- A thread of C++ is an object of the library with a method that runs what the program gave. -/
def threads : List Row :=
  let T := "_ZTSNSt6thread6_StateE"
  [row "_ZNSt6thread15_M_start_threadESt10unique_ptrINS_6_StateESt14default_deleteIS1_EEPFvvE" [.method (.there ⟨"", s!"vptr {T}", s!"vptr {T}"⟩) s!"{T}+16" [a 1] []]]

/-- It finds a function by a name that only the run knows. -/
def byName : List Row := ["dlsym", "dlvsym"].map fun f => row f [.dark out byItsName]

def all : List Row := row "std::plain" [] :: calls ++ quiet ++ bytes ++ lean ++ streams ++ threads ++ byName ++ (["dlopen", "dlerror", "dlclose"].map fun f => row f [])

end Ir.Rows.C
