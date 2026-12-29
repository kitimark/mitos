# compile one prototype with a main against the built program: build.sh <file.lean> <out>
S=/tmp/claude-0/s/454364024775/scratchpad; cd $S/w/dl/cli
P=$(lake env printenv LEAN_PATH); I=$PWD/.lake/build/ir
(cd $(dirname $1) && LEAN_PATH=$P lean -c $2.c $(basename $1) | grep error)
# only the files that have a source: old objects of a split stay in the folder
O=$(for f in $(git ls-files Cli Mitos | grep lean$); do echo $I/${f%.lean}.c.o.export; done)
leanc -O1 -o $2 $2.c $O
