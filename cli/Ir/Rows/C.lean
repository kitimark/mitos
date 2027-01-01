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

def calls : List Row :=
  [row "qsort" [run (a 3) [a 0, a 0]], row "qsort_r" [run (a 3) [a 0, a 0, a 4]], row "bsearch" [run (a 4) [a 0, a 1], .put out (a 1)], row "lfind" [run (a 4) [a 0, a 1], .put out (a 1)], row "lsearch" [run (a 4) [a 0, a 1], .put out (a 1), .put out (a 0)],
   -- A thread gives its result to who waits for it.
   row "pthread_create" [run (a 2) [a 3] [l "r"], .shared (l "done") "threads", .store (v "done") (.fix " result") (v "r")], row "thrd_create" [run (a 1) [a 2]],
   row "pthread_once" [run (a 1)], row "call_once" [run (a 1)], row "pthread_atfork" [run (a 0), run (a 1), run (a 2)],
   -- At the end of a thread or of the program, or when a signal comes. Nobody knows when, so it is here.
   row "pthread_key_create" [.shared (l "key") "thread keys", .load (l "x") (v "key") (.fix " value"), run (a 1) [v "x"]], row "pthread_setspecific" [.shared (l "key") "thread keys", .store (v "key") (.fix " value") (a 1)],
   row "pthread_getspecific" [.shared (l "key") "thread keys", .load out (v "key") (.fix " value")],
   row "signal" ([.shared (l "old") "signals", .load out (v "old") (.fix " f"), run (a 1)] ++ keep "signals" (a 1)), row "raise" (later "signals" []),
   row "atexit" (run (a 0) :: keep "exit" (a 0)), row "at_quick_exit" [run (a 0)], row "on_exit" [run (a 0) [a 1, a 1]], row "__cxa_atexit" [run (a 0) [a 1]], row "exit" (later "exit" []),
   row "ftw" [run (a 1)], row "nftw" [run (a 1)], row "scandir" [run (a 2), run (a 3)], row "twalk" [run (a 1)], row "tdestroy" [run (a 1)]]

/-- They call nothing that they get, and hand it to nobody. -/
def quiet : List Row :=
  (["free", "memset", "memcmp", "strlen", "strnlen", "strcmp", "strncmp", "strcasecmp", "strncasecmp", "strspn", "strcspn", "strtol", "strtoul", "strtoll", "strtoull", "strtod", "strerror", "atoi", "atol", "atof", "getenv",
    "printf", "fprintf", "sprintf", "snprintf", "vprintf", "vfprintf", "vsprintf", "vsnprintf", "puts", "fputs", "fputc", "putc", "putchar", "perror", "fclose", "fread", "fwrite", "fgetc", "getc", "fseek", "ftell", "rewind", "fflush", "feof", "ferror", "fileno",
    "sscanf", "fscanf", "__isoc99_sscanf", "__isoc99_fscanf", "open", "close", "read", "write", "pread", "pwrite", "lseek", "stat", "fstat", "lstat", "access", "unlink", "mkdir", "rmdir", "rename", "readlink", "fcntl", "ftruncate", "munmap",
    "gettimeofday", "time", "strftime", "utimes", "abort", "__assert_fail", "pthread_mutex_init", "pthread_mutex_lock", "pthread_mutex_unlock", "pthread_mutex_destroy", "pthread_cond_init", "pthread_cond_wait", "pthread_cond_signal", "pthread_cond_broadcast",
    "pthread_cond_destroy", "pthread_join", "pthread_detach", "pthread_self", "sleep", "usleep", "nanosleep", "abs", "labs", "rand", "srand", "isatty", "getpid",
    "stat64", "fstat64", "lstat64", "pread64", "pwrite64", "ftruncate64", "fcntl64", "fchmod", "fchown", "geteuid", "fopen", "fopen64", "__errno_location", "getrusage", "pclose", "sysconf", "clearerr",
    "pthread_attr_init", "pthread_attr_destroy", "pthread_rwlock_init", "pthread_rwlock_destroy", "pthread_rwlock_rdlock", "pthread_rwlock_wrlock", "pthread_rwlock_tryrdlock", "pthread_rwlock_trywrlock", "pthread_rwlock_unlock",
    -- libuv
    "uv_os_free_group", "uv_os_free_passwd", "uv_freeaddrinfo"].map fun f => row f []) ++
  -- New memory, and the same memory at another place.
  (["mmap", "mmap64"].map fun f => row f [.make out "memory"]) ++ [row "mremap" [.put out (a 0)]] ++
  -- They give back a place in what they got.
  (["strcpy", "strncpy", "strcat", "strncat", "strchr", "strrchr", "strstr", "strpbrk", "strtok", "memchr", "fgets", "getcwd"].map fun f => row f [.put out (a 0)])

/-! ### The library of C++

Most of it is in headers, as templates: containers, `std::function`, `std::visit`, the start of a thread. The reader has their steps, so they need no row. What is left is the
code of the library itself. -/

/-- How the names of these begin for the linker: strings, the start of the library's own buffers, exceptions and how they are thrown, sizes of hash tables, time and locale. They call
nothing of the program and keep nothing of it. Those that join the nodes of a tree or a list are not here, since what is in one node is found from another one then, and neither are
those that keep an exception. They stay code that nobody reads. -/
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

/-- It finds a function by a name that only the run knows. -/
def byName : List Row := ["dlsym", "dlvsym"].map fun f => row f [.dark out byItsName]

def all : List Row := row "std::plain" [] :: calls ++ quiet ++ streams ++ byName ++ (["dlopen", "dlerror", "dlclose"].map fun f => row f [])

end Ir.Rows.C
