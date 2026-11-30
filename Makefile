# Makefile -- lean4lisp developer entry points.
# All SBCL runs use --script (implies --no-userinit --no-sysinit), so local
# configuration such as Quicklisp cannot become a hidden dependency.

SBCL ?= sbcl

.PHONY: all build test exe rules tcb-size traceability mutants clean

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
