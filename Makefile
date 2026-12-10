.PHONY: all verify-lean verify-py paper clean

LEAN ?= $(shell command -v lean 2>/dev/null || echo $(HOME)/.elan/bin/lean)
UV ?= uv
PDFLATEX ?= pdflatex
BIBTEX ?= bibtex

PY_DEPS := --with numpy --with scipy --with mpmath --with sympy

all: verify-lean verify-py paper

verify-lean:
	$(LEAN) M7_Surviving_Doors.lean
	$(LEAN) QG_Loopholes_2_3_Closure.lean

verify-py:
	$(UV) run $(PY_DEPS) python3 verify/shard_a_sequestering.py
	$(UV) run $(PY_DEPS) python3 verify/shard_b_multiparticle_ckn.py
	$(UV) run $(PY_DEPS) python3 verify/probe_p2_fakeon.py
	$(UV) run $(PY_DEPS) python3 verify/shard_2_all_p_fakeon.py
	$(UV) run $(PY_DEPS) python3 verify/shard_3a_selftuning.py
	$(UV) run $(PY_DEPS) python3 verify/shard_3b_flux_landscape.py

paper:
	cd paper && $(PDFLATEX) -interaction=nonstopmode main.tex \
	  && $(BIBTEX) main \
	  && $(PDFLATEX) -interaction=nonstopmode main.tex \
	  && $(PDFLATEX) -interaction=nonstopmode main.tex

clean:
	rm -f paper/*.aux paper/*.log paper/*.bbl paper/*.blg paper/*.out \
	      paper/*.toc paper/*.fls paper/*.fdb_latexmk paper/*.synctex.gz
