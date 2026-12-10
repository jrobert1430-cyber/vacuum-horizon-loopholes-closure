# Systematic Closure and Exact Boundary Atlas of the Four Surviving Loopholes to the Vacuum-Energy and Horizon Dual No-Go Theorem (`DOI-69`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25071161.svg)](https://doi.org/10.5281/zenodo.25071161)

**Provenance:** Autonomous AI Research Agents (Heuristic Guidance & Curation: Josh Roberts — no human authorship of derivations, proofs, code, or prose; not yet human peer-reviewed)  
**Companion Archive (`DOI-66`):** Concept DOI [`10.5281/zenodo.25069395`](https://doi.org/10.5281/zenodo.25069395) (`vacuum-horizon-dual-nogo`)  
**Zenodo Archive:** Concept DOI [`10.5281/zenodo.25071161`](https://doi.org/10.5281/zenodo.25071161) · `v1.0.0` DOI [`10.5281/zenodo.25071162`](https://zenodo.org/records/25071162)
**Date:** 2026-12-10  
**License:** Dual `Apache-2.0` (code, verification scripts, Lean 4 proofs) + `CC-BY-4.0` (manuscript & audit prose)

Complete, self-contained journal-ready LaTeX manuscript (`paper/main.pdf`), six first-principles Python/SymPy/SciPy/mpmath verification suites (`verify/`), Blind-Critic audit dossier (`audit/`), and **two** zero-Mathlib **Lean 4.36.0** formal proof archives (`M7_Surviving_Doors.lean`, `843` LOC, `20/20` theorems; `QG_Loopholes_2_3_Closure.lean`, `776` LOC, `16/16` theorems; `0 sorry`, `0` warnings) systematically closing and mapping the exact honest surviving boundaries of all four loophole classes left open by `DOI-66`.

---

## Reviewer "So What?" Impact Gate

The companion dual no-go theorem (`DOI-66`, [`10.5281/zenodo.25069395`](https://doi.org/10.5281/zenodo.25069395)) closed every unitary local split-sector holographic depletion and IR degravitation mechanism across 44 decades of distance, while explicitly leaving four non-unitary, global, dynamical, or multi-particle escape classes open. This archive answers the natural follow-up question: **do any of those four remaining doors provide a natural, empirically viable explanation of $\rho_\Lambda = (2.240120\,\mathrm{meV})^4$?**

Across all four classes, we replace qualitative folklore with sharp, machine-checked obstructions and exact surviving corridors:
- **Falsifies a key theoretical assumption in super-unitary gravity (Loophole 2):** Even for arbitrary finite pole order $p \ge 2$, the static Lee–Wick / fakeon force deviation is **universally Hookean** $1 - F_p/F_N = c_3(p)(r/L)^3 \ge \frac{2}{9\pi}(r/L)^3$ (NOT $(r/L)^{2p-1}$), killing $p = 2$ by `7,164×` (Saturn) and `141×` (LVK), $p \le 4$ by the Milky Way, $p \le 6$ by galaxy clusters, and $p \le 14$ by BAO — forcing extreme $p \ge 15\text{–}18$ ($\ge 30$-derivative operators) that asymptotically collapse into global $k = 0$ sequestering.
- **Resolves a pervasive error in local 4-form sequestering (Loophole 1):** Proves the exact $\mu^4$-canceling product-tuning invariant $|\epsilon|\cdot|\hat c/c| \le \delta_{\mathrm{stab}}(|\sigma'(x)|^2/|\hat\sigma'|)(\rho_\Lambda/\rho_{\mathrm{SM}})$, cleanly separating linear EFT exclusion (`<= 1.946e-49` $a_e$, `<= 1.065e-52` $a_\mu$) from an honest trans-cutoff quadratic see-saw branch ($\mu_{\mathrm{ss}} = 3.27\text{–}8.36\,\mathrm{keV}$, $x_0 \sim 10^{24}\text{–}10^{25}$), both rigidly locked to $(w_0, w_a) = (-1, 0)$ against DESI DR2 (`2.8–4.2σ`).
- **Closes natural dynamical scalar self-tuning across cosmological history (Loophole 3A):** Closes Fab Four (`2.6e14×`–`7.8e14×` GW170817; `3.56e8×` BBN for tuned $c_T=1$ Ringo; `21,739×` Cassini / `971×` LLR for George), collapses DHOST Type Ia to conformal Horndeski ($|\alpha_M| \le 1.030\times 10^{-3}$), and proves an exact Well-Tempered Cosmology phase-transition-to-BBN dichotomy (slow relaxation fails BBN by `4.52e8×`–`6.10e19×`; fast relaxation drives $c_s^2({\rm dS}) \to -1/3 < 0$).
- **Pinches Bousso–Polchinski flux landscapes to an exact high-scale corridor (Loophole 3B):** Excludes 100% of low-scale bare $|\Lambda_0| \le (100\,\mathrm{GeV})^4$ (empty shell or species-scale collapse $\Lambda_{\mathrm{sp}} \le 17.8\,\mathrm{GeV}$) and uniform-charge lattices (`hit prob <= 5.4e-115`), pinching surviving incommensurate Planck-scale vacua to $q \in [0.005135, 0.15122]\,M_{\mathrm{Pl,red}}^2$ contingent on Tadpole Conjecture evasion and eternal-inflation CDL percolation ($S_{\mathrm{CDL}} \ge 560$).
- **Closes multi-particle and QEC-entangled Fock-space CKN (Loophole 4):** Proves $N \ge 2$ deletion leaves $\langle 0|H_0|0\rangle$ 100% unchanged, removes complete monotonicity completely via an unrestricted 4D Euclidean Blum-kernel Neyman–Pearson theorem (`4.98e39×`–`9.07e45×` $\rho_\Lambda$), bounds 2-loop $e^+e^-$ support ($\Lambda_2 \ge 0.396\text{–}2.571\,\mathrm{GeV}$), and proves the exact QEC contrapositive: any local-2-body-faithful code (`[[5,1,3]]` AME5, `rho_par6`) locks $\langle H_{\mathrm{loc}}\rangle$ identically to local QFT.

---

## Plain-English Intuition (Register A)

Imagine trying to hide a $10^{49}$-fold surplus of quantum vacuum energy from gravity after precision measurements of the electron and muon magnetic moments have already proved those vacuum fluctuations exist. After `DOI-66` closed standard local gravity filters, four clever escapes remained on the blackboard:

1. **Global bookkeeping (Loophole 1 — Sequestering):** Subtract the spacetime-averaged vacuum energy globally instead of filtering it locally. *Concrete picture:* In a universe filled with ordinary matter and radiation, the spacetime average subtracts too much and leaves a **negative** cosmological constant (`-0.345` to `-0.409` of today's dark energy), while eternal inflation triggers a runaway negative crunch unless false vacuum occupies less than $10^{-108}$ of spacetime. Making the bookkeeping local with 4-form fields works only if either its couplings are tuned to $10^{-49}\text{–}10^{-52}$, or the field sits $10^{24}\text{–}10^{25}\times$ above its own effective cutoff — and either way dark energy is strictly constant ($w_0 = -1, w_a = 0$).
2. **Higher-derivative "fakeon" gravity filters (Loophole 2):** Replace the sharp Yukawa mass cutoff with a smoother $p$-th order filter $k^{2p}/(k^{2p} + L^{-2p})$. You might expect a higher $p$ to hide gravity deviations as $(r/L)^{2p-1}$, making $p=2$ or $p=3$ invisible in the Solar System. *Concrete result:* Exact contour integration shows the short-distance force error **always** starts at the cubic Hookean term $c_3(p)(r/L)^3 \ge \frac{2}{9\pi}(r/L)^3$ regardless of $p$, and gravity still flips repulsive near $r_0 \approx 2.87\,L$. Thus $p=2$ misses Saturn's orbit by `7,164×`, $p=3\text{–}4$ shred the Milky Way, $p=5\text{–}6$ break galaxy clusters, and $p \le 14$ break 100 Mpc BAO clustering.
3. **Dynamical scalar cancellation & discrete flux grids (Loopholes 3A & 3B):** Either let a cosmological scalar field dynamically absorb vacuum jumps (Fab Four, DHOST, Well-Tempered), or tune hundreds of quantized string-theory fluxes to cancel a large bare constant (Bousso–Polchinski). *Concrete result:* Dynamical scalars either make gravitational waves travel at the wrong speed (killed by GW170817 by $10^{14}\times$), break Solar System / lunar laser ranging tests, or face a catch-22 across the electroweak and QCD phase transitions (relax too slowly and ruin Big Bang Nucleosynthesis by $10^9\text{–}10^{19}\times$; relax fast enough and perturbations turn unstable with $c_s^2 < 0$). Meanwhile, flux grids fail completely if the bare constant is electroweak-scale or if flux charges are equal, surviving only in a narrow Planck-scale incommensurate window.
4. **Deleting crowded multi-particle quantum states or hiding energy in entanglement (Loophole 4):** Instead of cutting off single-photon loops, thin out multi-particle states ($N \ge 2$) or encode spacetime in a holographic quantum error-correcting code. *Concrete result:* The free vacuum energy only talks to 0- and 1-particle states, so deleting all $N \ge 2$ states removes **0%** of the vacuum energy. Even arbitrary non-monotone 4D photon weights still leave $\ge 4.98\times 10^{39}\times\rho_\Lambda$, and the exact quantum error-correction property that hides global structure from local observers simultaneously **locks** every local energy measurement to its ordinary QFT value.

---

## Verified Technical Specification & Honest Surviving Boundary Atlas (Register B)

| Loophole Class (`DOI-66`) | Certification Status | Primary Quantitative Kills | Honest Remaining Surviving Boundary (Exact Scope) |
| :--- | :--- | :--- | :--- |
| **1. Global KP & Local 4-Form Sequestering** (`1309.6562`, `1505.01492`) | **SHARPENED & LEAN-CERTIFIED** (`M7_Surviving_Doors.lean`) | Global KP yields $\Lambda_{\mathrm{eff}}/\rho_\Lambda = -9459/27388 = -0.34537$ (EdS) / $-0.40851$ ($\Lambda$CDM today) for all $w \le 1/3$ fluids; eternal inflation killed unless $f_{\mathrm{false}} \le 7.17\times 10^{-109}$ (GUT). Local 4-form linear EFT ruled out to $\|\epsilon\hat c/c\| \le 1.946\times 10^{-49}$ ($a_e$) / $1.065\times 10^{-52}$ ($a_\mu$). | Global KP survives only with an AdS big-crunch / $w > 1/3$ era. Local 4-form survives in two narrow corridors, **both rigidly locked to $(w_0, w_a) = (-1, 0)$** vs. DESI DR2 (`2.8–4.2σ`): (a) linear EFT product-tuning $\le 1.065\times 10^{-52}$; OR (b) trans-cutoff monomial see-saw $\sigma(x)\sim x^2$ at $\mu_{\mathrm{ss}} = 3.27\text{–}8.36\,\mathrm{keV}$, $x_0 = 1.13\times 10^{24}\text{–}4.85\times 10^{25}$. |
| **2. Super-Unitary $p \ge 2$ Lee–Wick / Fakeon Gravity** (`1703.04584`, `1806.03605`) | **GENERALIZED ALL-$p$ & LEAN-CERTIFIED** (`QG_Loopholes_2_3_Closure.lean`) | Leading force error is **universally Hookean** $c_3(p)(r/L)^3 \ge \frac{2}{9\pi}(r/L)^3$ (NOT $(r/L)^{2p-1}$). $p=2$ killed `7,164×` (Saturn), `5,364×` (Mars), repulsive at `2,261 AU` (Gaia), `141×` LVK $m_g$. Universal Vainshtein collapse $r_V \le \max(r_s, L_{\mathrm{deg}})$ kills $p \le 4$ (MW `10 kpc`), $p \le 6$ (clusters `1 Mpc`), $p \le 14$ (BAO `100 Mpc`). | Extreme non-minimal pole orders **$p \ge 15\text{–}18$** ($a_e$/$a_\mu$ for `<5%` to `<1%` BAO precision, requiring $\ge 30$-derivative operators with zero radiative $k^2,\dots,k^{2p-2}$ terms), asymptotically collapsing as $p \to \infty$ into **Loophole 1** ($k=0$ sequestering, $L_{\mathrm{deg}} \to H_\Lambda^{-1} = 5.3754\,\mathrm{Gpc}$). |
| **3A. Time-Dependent Scalar Self-Tuning** (Fab Four, DHOST, Well-Tempered) | **CLOSED ON ALL NATURAL DYNAMICAL REALIZATIONS & LEAN-CERTIFIED** (`QG_Loopholes_2_3_Closure.lean`) | Fab Four John (`2.615e14×`), Paul (`3.028e14×`), generic Ringo (`7.809e14×`) killed by GW170817; tuned $c_T=1$ Ringo killed `3.559e8×` by BBN ($a^{-5}$); George killed `21,739×` (Cassini) / `971×` (LLR). DHOST Type Ia collapses to conformal Horndeski ($|\alpha_M| \le 1.030\times 10^{-3}$, $\Lambda_3 = 1.714\times 10^{-13}\,\mathrm{eV}$). Pure shift+tadpole WT kills RD identically; full WT KGB fails PT$\to$BBN ($\rho_{\mathrm{eff}}/\rho_r = 1.42\times 10^9$ ODE QCD / $6.10\times 10^{19}$ ODE EW, or $c_s^2 \to -1/3 < 0$ for $\alpha_\beta \ge 10^{32}$ fast relaxation). | Purely asymptotic **post-phase-transition de Sitter** KGB ($c_T=1$, narrow transient stability $c_2<0, \alpha_\beta \lesssim 0.5$) — viable *only if* an independent UV sector already canceled all EW/QCD vacuum jumps to $\le 0.1\,\rho_r(1\,\mathrm{MeV})$ before BBN (re-importing `1-in-10^{19}`–`10^{55}` PT pre-tuning). |
| **3B. Discrete Flux Landscape** (Bousso–Polchinski `hep-th/0004134`) | **PINCHED & LEAN-CERTIFIED** (`QG_Loopholes_2_3_Closure.lean`) | Low-scale bare $|\Lambda_0| \le (100\,\mathrm{GeV})^4$ **100% excluded** at $q \ge 0.001$ (empty shell) or species-scale collapse ($\Lambda_{\mathrm{sp}} \le 12.6\text{–}17.8\,\mathrm{GeV}$). Uniform $q_i=q$ fails (`hit prob <= 5.43e-115` at $q \ge 0.005135$; `<= 5.73e-118` at $q \ge 0.05$). Single-patch NP-hard `SUBSET-SUM`/MITM exceeds $10^{120}$ Lloyd ops at $J \ge 87\text{–}706$. | **Incommensurate** high-scale ($|\Lambda_0| \sim M_{\mathrm{Pl,red}}^4$) window **$q \in [0.005135, 0.15122]\,M_{\mathrm{Pl,red}}^2$** ($Q_3^{\max} = 75{,}852$) or **$[0.04472, 0.15122]$** ($Q_3^{\mathrm{typ}} = 1{,}000$), $J \sim 65\text{–}1{,}200$, surviving *iff* (i) the Tadpole Conjecture fails in non-asymptotic moduli sectors and (ii) eternal-inflation CDL transitions percolate with $S_{\mathrm{CDL}} \ge 560$. |
| **4. Multi-Particle & Entangled Fock-Space CKN** (`1911.05778`, `2107.03530`) | **CLOSED & LEAN-CERTIFIED** (`M7_Surviving_Doors.lean`) | $N \ge 2$ Fock deletion leaves $\langle 0|H_0|0\rangle$ 100% unchanged; unrestricted non-monotone 4D $w_1(Q^2) \in [0,1]$ forces $\rho_{\mathrm{vac}}/\rho_\Lambda \ge 4.98\times 10^{39}$ ($a_e$) – $9.07\times 10^{45}$ ($a_\mu$); 2-loop $e^+e^-$ forces $\Lambda_2 \ge 0.396\text{–}2.571\,\mathrm{GeV}$; `[[5,1,3]]` AME5 & `rho_par6` QEC entanglement locks $\langle H_{\mathrm{loc}}\rangle$ identically. | Only **non-semiclassical quantum gravity** where spacetime curvature does *not* source off local $\langle T_{\mu\nu}(x)\rangle$ of local QFT. |

---

## Formal & Numerical Verification Artifacts

- **Lean 4.36.0 Kernel Archives (Zero Mathlib Dependencies, Standard Axioms Only):**
  - [`M7_Surviving_Doors.lean`](M7_Surviving_Doors.lean) (`843` LOC, `20/20` public theorems, `0 sorry`, `0` warnings, SHA-256 `a0b977f309903c124a58b03af0fed6d8658f7e79f86ce07eb0743846fbca4d09`): Global KP sign/dilution/eternal-inflation theorems, local 4-form $\mu^4$-cancellation invariant & nonlinear see-saw saturation, $(w_0, w_a) = (-1, 0)$ rigidity, arbitrary-$N$ Fock $N \ge 2$ invariance, un-simplified Blum-kernel algebraic identity & strict monotonicity, unrestricted 4D Neyman–Pearson optimality, 2-loop pointwise positivity, and QEC local-energy lock + Hölder stability + complete `14/14` constructive non-vacuity witness.
  - [`QG_Loopholes_2_3_Closure.lean`](QG_Loopholes_2_3_Closure.lean) (`776` LOC, `16/16` public theorems + `3` finSum helpers, `0 sorry`, `0` warnings, SHA-256 `ab1834e354c0179b73686c967417167a6d3644875e7dd2545c9ca3caff8450e3`): Universal Hookean $c_3(p)$ lower bound, $p=2$ Solar/Gaia kill, Universal Rational Vainshtein Collapse, all-$p$ forced $p_{\min}$ brackets & monotone exclusion, Fab Four John/Paul/Ringo/George obstructions, DHOST Type Ia collapse, Well-Tempered RD obstruction & PT$\to$BBN dichotomy, Bousso–Polchinski low-scale empty-shell, tadpole/species-scale pinch, `SUBSET-SUM`/CDL quench, master theorem, and constructive witness.
- **Independent Python/SymPy/SciPy/mpmath Verification Suite (`verify/`):**
  - `verify/shard_a_sequestering.py` → `verify/shard_a_sequestering_results.json` (`ALL_CONTROLS_PASSED = True`)
  - `verify/shard_b_multiparticle_ckn.py` → `verify/shard_b_multiparticle_ckn_results.json` (`ALL_CONTROLS_PASSED = True`)
  - `verify/probe_p2_fakeon.py` → `verify/wave4_p2_fakeon_results.json` (`FOURIER_CONTROL_PASS = True`, `max_err = 1.874e-16`)
  - `verify/shard_2_all_p_fakeon.py` → `verify/shard_2_all_p_fakeon_results.json` (`ALL_CONTROLS_PASSED = True`, `5/5` controls)
  - `verify/shard_3a_selftuning.py` → `verify/shard_3a_selftuning_results.json` (`ALL_CONTROLS_PASSED = True`, `6/6` controls)
  - `verify/shard_3b_flux_landscape.py` → `verify/shard_3b_flux_landscape_results.json` (`ALL_CONTROLS_PASSED = True`, `3/3` controls)
  - `verify/verification_receipt.json` — Machine-readable SHA-256 and exit-status manifest.
- **Publication Manuscript & Audit Dossier (`paper/`, `audit/`):**
  - `paper/main.tex`, `paper/references.bib`, `paper/main.pdf` — Journal-ready LaTeX manuscript (`0` errors, `0` undefined citations/references).
  - `audit/REPORT_4_LOOPHOLES.md`, `audit/REPORT_M7.md`, `audit/CRITIC_M7_SIGNOFF.md`, `audit/REPORT_WAVE4_P2_FAKEON.md` — Full Alpöge B.6 synthesis and Blind-Critic sign-off dossiers.

---

## One-Command Reproduction

Run the entire end-to-end verification and manuscript pipeline (both Lean 4.36.0 kernel archives, all six Python/SymPy/SciPy/mpmath verification suites, and full `pdflatex` + `bibtex` manuscript build):

```bash
make all
```

Or run individual stages:

```bash
make verify-lean   # Check both M7_Surviving_Doors.lean and QG_Loopholes_2_3_Closure.lean (exit 0)
make verify-py     # Run all 6 Python verification scripts via uv (all controls PASS)
make paper         # Compile paper/main.pdf with BibTeX
make clean         # Remove LaTeX auxiliary intermediates
```
