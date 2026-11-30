# Makefile -- lean4lisp developer entry points.
# All SBCL runs use --script (implies --no-userinit --no-sysinit), so local
# configuration such as Quicklisp cannot become a hidden dependency.

SBCL ?= sbcl

.PHONY: all build test exe rules tcb-size traceability mutants clean fetch-arena arena

all: test

build:
	$(SBCL) --script scripts/build.lisp lean4lisp

test:
	$(SBCL) --script scripts/test.lisp

exe:
	$(SBCL) --script scripts/build-exe.lisp

rules: exe
	./build/lean4lisp rules

tcb-size:
	@scripts/tcb-size.sh

clean:
	rm -rf build

traceability:
	$(SBCL) --script scripts/traceability.lisp

mutants:
	python3 scripts/mutants.py

# Lean Kernel Arena corpus (corpus/ is gitignored; see doc/research/arena-corpus.md).
fetch-arena:
	scripts/fetch-arena.sh

# Run our checker over the arena corpus. Pass options with ARENA_ARGS,
# for example: make arena ARENA_ARGS="-j 4 tutorial/"
arena: exe
	python3 -I scripts/run-arena.py $(ARENA_ARGS)
