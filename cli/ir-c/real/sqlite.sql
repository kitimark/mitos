create table t(a integer primary key, b text, c real); create index i on t(b,c);
with recursive n(x) as (select 1 union all select x+1 from n where x<500) insert into t select x, 'r'||(x%37), x*1.5 from n;
select b, count(*), sum(c), avg(c), group_concat(a) from t group by b having count(*)>3 order by 2 desc, b limit 5;
create view v as select * from t where b like 'r1%'; select count(*) from v join t using(a) left join t z on z.b=v.b;
create trigger tr after delete on t begin insert into t values(old.a+10000, old.b, 0); end; delete from t where a%7=0;
select row_number() over (partition by b order by c), rank() over (order by b), lag(c,1) over(order by a) from t limit 5;
begin; update t set c=c+1 where b='r3'; savepoint s; drop view v; rollback to s; commit; vacuum; analyze; pragma integrity_check; pragma table_info(t);
select json_extract('{"a":[1,2,{"b":3}]}','$.a[2].b'), json_group_array(a) from (select a from t limit 3); select value from json_each('[1,2,3]');
select date('2020-01-01','+1 month'), strftime('%s','now')>0, printf('%.3f %s %d',1.5,'x',3), hex(randomblob(4))<>'', quote('a''b'), abs(-3), round(2.567,1), substr('hello',2,3), replace('aba','a','c'), instr('abc','c');
create virtual table f using fts5(x); insert into f values('hello world'),('hello there'); select highlight(f,0,'<','>') from f where f match 'hello' order by rank;
create virtual table r using rtree(id,x0,x1); insert into r values(1,0,1),(2,3,4); select id from r where x0>1;
explain query plan select * from t where b='r1'; select a from t where b in (select b from t where a<10) intersect select a from t where a<50 except select 3; attach ':memory:' as m; create table m.q as select * from t; detach m;
.tables
.mode csv
select * from t limit 2;
.dump t
