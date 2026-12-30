#include <lean/lean.h>
#include <sqlite3.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <unistd.h>
#define S(i) lean_mk_string_from_bytes((const char*)sqlite3_column_text(q,i), sqlite3_column_bytes(q,i))
// Array String of names and FloatArray-like flat Array Nat of rows
LEAN_EXPORT lean_obj_res mitos_lite(b_lean_obj_arg f, lean_obj_arg w){
  sqlite3*d; sqlite3_stmt*q; if(sqlite3_open_v2(lean_string_cstr(f),&d,SQLITE_OPEN_READONLY,0)) return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("open")));
  lean_object*t=lean_mk_empty_array(),*r=lean_mk_empty_array(); int rc;
  if(sqlite3_prepare_v2(d,"select t from s order by id",-1,&q,0)) goto bad;
  while((rc=sqlite3_step(q))==SQLITE_ROW) t=lean_array_push(t,S(0)); sqlite3_finalize(q); if(rc!=SQLITE_DONE) goto bad;
  if(sqlite3_prepare_v2(d,"select k,a,b,c,d,e,f from r order by rowid",-1,&q,0)) goto bad;
  while((rc=sqlite3_step(q))==SQLITE_ROW) for(int i=0;i<7;i++) r=lean_array_push(r,lean_box((size_t)sqlite3_column_int64(q,i))); sqlite3_finalize(q); if(rc!=SQLITE_DONE) goto bad;
  sqlite3_close(d); lean_object*p=lean_alloc_ctor(0,2,0); lean_ctor_set(p,0,t); lean_ctor_set(p,1,r); return lean_io_result_mk_ok(p);
  bad: return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(sqlite3_errmsg(d)))); }
