/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.LiebThirring.AtomicHamiltonian
public import PaperLib.Analysis.LiebThirring.HartreeFockMuller
public import PaperLib.Analysis.LiebThirring.ThomasFermiHydrogen
public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Analysis.LiebThirring.Gaussian
import PaperLib.Analysis.Variational.LiebVariationalPrinciple
import PaperLib.Analysis.Variational.ThomasFermiStability
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Large-$Z$ Atomic Ground State Asymptotics: Fefferman–Seco, Bach, and Siedentop

This module consolidates the canonical third-order asymptotic theorems for large neutral
non-relativistic atoms with kinetic energy $T(\mathbf{p}) = \frac{1}{2}\mathbf{p}^2$ and spin
multiplicity $q \ge 1$ under a single general published asymptotic pillar combined with our
unconditional proof of Lieb's variational principle
(`PaperLib.LiebThirring.atomicGroundStateEnergy_le_hartreeFockGroundStateEnergy`):

* **Unified Fefferman–Seco–Bach third-order enclosure**
  (`PaperLib.LiebThirring.feffermanSeco_atomic_thirdOrder_bounds`,
 the sole live external megatheorem in this cluster):
  for every fixed spin multiplicity $q \ge 1$, letting
  $$E_{\mathrm{FS}}(q, Z) = \left(\frac{q}{2}\right)^{2/3} e_{\mathrm{TF}} Z^{7/3} +
    \frac{q}{4} Z^2 - \frac{9 + q}{11} \left(\frac{q}{2}\right)^{1/3} c_{\mathrm{S}} Z^{5/3},$$
  we have for every $\varepsilon > 0$ and all sufficiently large $Z$,
  $$E_{\mathrm{FS}}(q, Z) - \varepsilon Z^{5/3} \le E_{\mathrm{Q}}(q, Z)
    \qquad\text{and}\qquad
    E_{\mathrm{HF}}(q, Z) \le E_{\mathrm{FS}}(q, Z) + \varepsilon Z^{5/3}.$$

Combining this two-sided asymptotic enclosure with Lieb's variational principle
$E_{\mathrm{Q}}(q, Z) \le E_{\mathrm{HF}}(q, Z)$ (proved unconditionally in
`PaperLib.Analysis.Variational.LiebVariationalPrinciple`) yields the complete sandwich
$$E_{\mathrm{FS}}(q, Z) - \varepsilon Z^{5/3} \le E_{\mathrm{Q}}(q, Z)
  \le E_{\mathrm{HF}}(q, Z) \le E_{\mathrm{FS}}(q, Z) + \varepsilon Z^{5/3},$$
from which we prove as `@[megatheorem_corollary]` theorems:

1. General spin-$q$ third-order asymptotics for both $E_{\mathrm{Q}}(q, Z)$ and
   $E_{\mathrm{HF}}(q, Z)$ (`PaperLib.LiebThirring.atomicGroundStateEnergy_asymptotics_of_pos`,
   `PaperLib.LiebThirring.hartreeFockGroundStateEnergy_asymptotics_of_pos`).
2. **Fefferman–Seco (1990, 1994)** (`LiebThirring.feffermanSeco_atomicGroundState_asymptotics`,
 specializing to spin-$1/2$ neutral atoms $q = 2$).
3. **Bach (1993)** (`LiebThirring.bach_atomicGroundState_sub_hartreeFock_isLittleO`,
 establishing $E_{\mathrm{Q}}(q, Z) - E_{\mathrm{HF}}(q, Z) =
   o(Z^{5/3})$ for every $q \ge 1$).
4. **Siedentop (2009, 2014)** (`LiebThirring.siedentop_muller_sub_hartreeFock_isLittleO`,
 proved unconditionally under standard Lean axioms via
   `PaperLib.Variational.muller_sub_hartreeFock_isLittleO`) and the resulting Müller and sandwiched
   functional asymptotics.

Under standard Lean axioms alone we also establish exact vacuum ($Z = 0$) evaluations, uniform
$O(Z^3)$ growth bounds, and hypothesis-sharpness counterexamples refuting the enclosure for
$\varepsilon < 0$ (via Lieb's variational principle), refuting the Fefferman–Seco expansion at
degenerate spin multiplicity $q = 0$, and refuting
$\mathcal{E}_Z^{\mathrm{M}}(\gamma) \le \mathcal{E}_Z^{\mathrm{HF}}(\gamma)$ when the fermionic
Pauli bound $\gamma \le 1$ is dropped.

## Main declarations

* Published external pillar: `PaperLib.LiebThirring.feffermanSeco_atomic_thirdOrder_bounds`.
* Model definition and algebraic lemmas: `PaperLib.LiebThirring.feffermanSecoModel`,
  `PaperLib.LiebThirring.feffermanSecoModel_def`, `PaperLib.LiebThirring.feffermanSecoModel_two`,
  `PaperLib.LiebThirring.feffermanSecoModel_zero_right`,
  `PaperLib.LiebThirring.feffermanSecoModel_zero_left`.
* `@[megatheorem_corollary]` consequences:
  `PaperLib.LiebThirring.atomicGroundStateEnergy_asymptotics_of_pos`,
  `PaperLib.LiebThirring.hartreeFockGroundStateEnergy_asymptotics_of_pos`,
  `LiebThirring.feffermanSeco_atomicGroundState_asymptotics`,
  `LiebThirring.bach_atomicGroundState_sub_hartreeFock_isLittleO`,
  `LiebThirring.hartreeFockGroundStateEnergy_asymptotics`,
  `LiebThirring.mullerGroundStateEnergy_asymptotics`,
  `LiebThirring.atomicGroundStateEnergy_sub_mullerGroundStateEnergy_isLittleO`,
  `LiebThirring.isLittleO_of_sandwiched_muller_hartreeFock`.
* Unmarked theorems (under standard Lean axioms):
  `PaperLib.LiebThirring.feffermanSeco_thirdOrder_bounds_zero`,
  `PaperLib.LiebThirring.not_feffermanSeco_thirdOrder_bounds_of_neg_eps`,
  `LiebThirring.siedentop_muller_sub_hartreeFock_isLittleO`,
  `LiebThirring.atomicGroundStateEnergy_sub_hartreeFockGroundStateEnergy_zero`,
  `LiebThirring.mullerGroundStateEnergy_sub_hartreeFockGroundStateEnergy_zero`,
  `LiebThirring.feffermanSeco_model_zero`,
  `LiebThirring.mullerGroundStateEnergy_sub_hartreeFockGroundStateEnergy_isBigO_cube`,
  `LiebThirring.atomicGroundStateEnergy_zero_spin`,
  `LiebThirring.not_feffermanSeco_asymptotics_zero_spin`,
  `LiebThirring.exists_hartreeFockEnergy_lt_mullerEnergy_of_not_le_one`.

## References

* C. L. Fefferman and L. A. Seco, *On the energy of a large atom*, Bull. Amer. Math. Soc. (N.S.)
  **23** (1990), no. 2, 525–530, Theorem (p. 526), DOI: 10.1090/S0273-0979-1990-15969-5,
  MR1049174, Zbl 0735.35089.
* C. L. Fefferman and L. A. Seco, *On the Dirac and Schwinger corrections to the ground-state
  energy of an atom*, Adv. Math. **107** (1994), no. 1, 1–185, Theorem (p. 4),
  DOI: 10.1006/aima.1994.1060, MR1287259, Zbl 0821.35107.
* V. Bach, *Accuracy of mean field approximations for atoms and molecules*, Comm. Math. Phys.
  **155** (1993), no. 2, 295–310, Theorem 1, DOI: 10.1007/BF02097395, MR1230927, Zbl 0796.46060.
* E. H. Lieb, *Variational principle for many-fermion systems*, Phys. Rev. Lett. **46** (1981),
  no. 7, 457–459, DOI: 10.1103/PhysRevLett.46.457, MR0605717.
* H. Siedentop, *Das asymptotische Verhalten der Grundzustandsenergie des Müllerfunktionals für
  schwere Atome*, J. Phys. A: Math. Theor. **42** (2009), no. 8, 085201, Satz 1,
  DOI: 10.1088/1751-8113/42/8/085201, MR2525243, Zbl 1161.81414.
* H. Siedentop, *The quantum energy agrees with the Müller energy up to third order*, in
  *Many-Electron Approaches in Physics, Chemistry and Mathematics* (V. Bach and L. Delle Site,
  eds.), Springer (2014), pp. 207–217, Theorem 1, DOI: 10.1007/978-3-319-06379-9_11,
  ISBN 978-3-319-06378-2.
* Heinz Siedentop, *On Csanyi's and Arias' Functional for Ground States Energy of Multi-Particle
  Fermion Systems: Asymptotics*, arXiv:2603.15301 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Asymptotics ContinuousLinearMap Filter InnerProductSpace MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace PaperLib.LiebThirring

/-! ### 1. General Spin-$q$ Fefferman–Seco–Bach Third-Order Asymptotic Pillar -/

section ThirdOrderPillar

/-- The three-term Fefferman–Seco–Schwinger asymptotic energy model for a neutral non-relativistic
atom of nuclear charge $Z$ and spin multiplicity $q$ (kinetic energy
$T(\mathbf{p}) = \frac{1}{2}\mathbf{p}^2$):
$$E_{\mathrm{FS}}(q, Z) = \left(\frac{q}{2}\right)^{2/3} e_{\mathrm{TF}} Z^{7/3} +
  \frac{q}{4} Z^2 - \frac{9 + q}{11}\left(\frac{q}{2}\right)^{1/3} c_{\mathrm{S}} Z^{5/3}.$$
The three terms are the Thomas–Fermi energy, the Scott correction $\frac{q}{4} Z^2$, and the
combined Dirac exchange ($\frac{9}{11}$) and Schwinger semiclassical gradient ($\frac{q}{11}$)
corrections. At $q = 2$ this recovers
$e_{\mathrm{TF}} Z^{7/3} + \frac{1}{2} Z^2 - c_{\mathrm{S}} Z^{5/3}$. -/
def feffermanSecoModel (q Z : ℕ) : ℝ :=
  ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * _root_.LiebThirring.thomasFermiHydrogenEnergy *
      (Z : ℝ) ^ (7 / 3 : ℝ) +
    ((q : ℝ) / 4) * (Z : ℝ) ^ 2 -
    ((9 + (q : ℝ)) / 11) * ((q : ℝ) / 2) ^ (1 / 3 : ℝ) * _root_.LiebThirring.schwingerConst *
      (Z : ℝ) ^ (5 / 3 : ℝ)

/-- Definitional unfolding of `feffermanSecoModel`. -/
theorem feffermanSecoModel_def (q Z : ℕ) :
    feffermanSecoModel q Z =
      ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * _root_.LiebThirring.thomasFermiHydrogenEnergy *
          (Z : ℝ) ^ (7 / 3 : ℝ) +
        ((q : ℝ) / 4) * (Z : ℝ) ^ 2 -
        ((9 + (q : ℝ)) / 11) * ((q : ℝ) / 2) ^ (1 / 3 : ℝ) * _root_.LiebThirring.schwingerConst *
          (Z : ℝ) ^ (5 / 3 : ℝ) := by
  rfl

/-- At spin multiplicity $q = 2$ (spin-$1/2$ electrons), `feffermanSecoModel 2 Z` equals the
standard three-term Fefferman–Seco expansion
$e_{\mathrm{TF}} Z^{7/3} + \frac{1}{2} Z^2 - c_{\mathrm{S}} Z^{5/3}$. -/
theorem feffermanSecoModel_two (Z : ℕ) :
    feffermanSecoModel 2 Z =
      _root_.LiebThirring.thomasFermiHydrogenEnergy * (Z : ℝ) ^ (7 / 3 : ℝ) +
        (1 / 2 : ℝ) * (Z : ℝ) ^ 2 - _root_.LiebThirring.schwingerConst * (Z : ℝ) ^ (5 / 3 : ℝ) := by
  rw [feffermanSecoModel_def]
  have h22 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  have h24 : ((2 : ℕ) : ℝ) / 4 = 1 / 2 := by norm_num
  have h92 : (9 + ((2 : ℕ) : ℝ)) / 11 = 1 := by norm_num
  rw [h22, h24, h92, Real.one_rpow, Real.one_rpow]
  ring

/-- At vacuum nuclear charge $Z = 0$, `feffermanSecoModel q 0 = 0` for every $q \in \mathbb{N}$. -/
theorem feffermanSecoModel_zero_right (q : ℕ) : feffermanSecoModel q 0 = 0 := by
  rw [feffermanSecoModel_def]
  simp [Real.zero_rpow (by norm_num : (7 / 3 : ℝ) ≠ 0),
    Real.zero_rpow (by norm_num : (5 / 3 : ℝ) ≠ 0)]

/-- At degenerate spin multiplicity $q = 0$, `feffermanSecoModel 0 Z = 0` for every
$Z \in \mathbb{N}$. -/
theorem feffermanSecoModel_zero_left (Z : ℕ) : feffermanSecoModel 0 Z = 0 := by
  rw [feffermanSecoModel_def]
  simp [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]

/-- **Fefferman–Seco–Bach Third-Order Atomic Energy Bounds (1990, 1993, 1994)**: For every fixed
spin multiplicity $q \ge 1$ and non-relativistic neutral atoms with kinetic energy
$T(\mathbf{p}) = \frac{1}{2}\mathbf{p}^2$, the quantum ground state energy $E_{\mathrm{Q}}(q, Z)$
and Hartree–Fock ground state energy $E_{\mathrm{HF}}(q, Z)$ satisfy the two-sided third-order
asymptotic bounds: for every $\varepsilon > 0$ and all sufficiently large $Z \in \mathbb{N}$,
$$E_{\mathrm{FS}}(q, Z) - \varepsilon Z^{5/3} \le E_{\mathrm{Q}}(q, Z)
  \qquad\text{and}\qquad
  E_{\mathrm{HF}}(q, Z) \le E_{\mathrm{FS}}(q, Z) + \varepsilon Z^{5/3}.$$
Combined with Lieb's variational principle $E_{\mathrm{Q}}(q, Z) \le E_{\mathrm{HF}}(q, Z)$
(proved unconditionally in `PaperLib.Analysis.Variational.LiebVariationalPrinciple`), this yields
both the third-order Fefferman–Seco asymptotic expansion for $E_{\mathrm{Q}}(q, Z)$ and
$E_{\mathrm{HF}}(q, Z)$ and Bach's $E_{\mathrm{Q}}(q, Z) - E_{\mathrm{HF}}(q, Z) = o(Z^{5/3})$
accuracy theorem.

Published references:
* C. L. Fefferman and L. A. Seco, *On the energy of a large atom*, Bull. Amer. Math. Soc. (N.S.)
  **23** (1990), no. 2, 525–530, Theorem (p. 526), DOI: 10.1090/S0273-0979-1990-15969-5,
  MR1049174, Zbl 0735.35089.
* C. L. Fefferman and L. A. Seco, *On the Dirac and Schwinger corrections to the ground-state
  energy of an atom*, Adv. Math. **107** (1994), no. 1, 1–185, Theorem (p. 4),
  DOI: 10.1006/aima.1994.1060, MR1287259, Zbl 0821.35107.
* V. Bach, *Accuracy of mean field approximations for atoms and molecules*, Comm. Math. Phys.
  **155** (1993), no. 2, 295–310, Theorem 1, DOI: 10.1007/BF02097395, MR1230927, Zbl 0796.46060.
* E. H. Lieb, *Variational principle for many-fermion systems*, Phys. Rev. Lett. **46** (1981),
  no. 7, 457–459, DOI: 10.1103/PhysRevLett.46.457, MR0605717.
* H. Siedentop, *Das asymptotische Verhalten der Grundzustandsenergie des Müllerfunktionals für
  schwere Atome*, J. Phys. A: Math. Theor. **42** (2009), no. 8, 085201, Satz 1,
  DOI: 10.1088/1751-8113/42/8/085201, MR2525243, Zbl 1161.81414.
* H. Siedentop, *The quantum energy agrees with the Müller energy up to third order*, in
  *Many-Electron Approaches in Physics, Chemistry and Mathematics* (V. Bach and L. Delle Site,
  eds.), Springer (2014), pp. 207–217, Theorem 1, DOI: 10.1007/978-3-319-06379-9_11,
  ISBN 978-3-319-06378-2. -/
megatheorem feffermanSeco_atomic_thirdOrder_bounds {q : ℕ} (hq : 1 ≤ q) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ Z : ℕ in atTop,
      feffermanSecoModel q Z - ε * (Z : ℝ) ^ (5 / 3 : ℝ) ≤
        _root_.LiebThirring.atomicGroundStateEnergy q Z ∧
      _root_.LiebThirring.hartreeFockGroundStateEnergy q Z ≤
        feffermanSecoModel q Z + ε * (Z : ℝ) ^ (5 / 3 : ℝ)

/-- **General spin-$q$ Fefferman–Seco quantum energy asymptotics**: for every fixed spin
multiplicity $q \ge 1$,
$$E_{\mathrm{Q}}(q, Z) = E_{\mathrm{FS}}(q, Z) + o(Z^{5/3}) \qquad (Z \to \infty).$$ -/
@[megatheorem_corollary]
theorem atomicGroundStateEnergy_asymptotics_of_pos {q : ℕ} (hq : 1 ≤ q) :
    (fun Z : ℕ ↦ _root_.LiebThirring.atomicGroundStateEnergy q Z - feffermanSecoModel q Z) =o[atTop]
      fun Z : ℕ ↦ (Z : ℝ) ^ (5 / 3 : ℝ) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [feffermanSeco_atomic_thirdOrder_bounds hq c hc] with Z ⟨hlow, hupp⟩
  have hlvp := atomicGroundStateEnergy_le_hartreeFockGroundStateEnergy hq Z
  have hZ53 : 0 ≤ (Z : ℝ) ^ (5 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg Z) _
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hZ53, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **General spin-$q$ Fefferman–Seco Hartree–Fock energy asymptotics**: for every fixed spin
multiplicity $q \ge 1$,
$$E_{\mathrm{HF}}(q, Z) = E_{\mathrm{FS}}(q, Z) + o(Z^{5/3}) \qquad (Z \to \infty).$$ -/
@[megatheorem_corollary]
theorem hartreeFockGroundStateEnergy_asymptotics_of_pos {q : ℕ} (hq : 1 ≤ q) :
    (fun Z : ℕ ↦
        _root_.LiebThirring.hartreeFockGroundStateEnergy q Z - feffermanSecoModel q Z) =o[atTop]
      fun Z : ℕ ↦ (Z : ℝ) ^ (5 / 3 : ℝ) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [feffermanSeco_atomic_thirdOrder_bounds hq c hc] with Z ⟨hlow, hupp⟩
  have hlvp := atomicGroundStateEnergy_le_hartreeFockGroundStateEnergy hq Z
  have hZ53 : 0 ≤ (Z : ℝ) ^ (5 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg Z) _
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hZ53, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Unconditional base case ($Z = 0$)** for `feffermanSeco_atomic_thirdOrder_bounds` (proved
under standard Lean axioms): at $Z = 0$, both inequalities hold with equality for every $q$ and
every $\varepsilon > 0$. -/
theorem feffermanSeco_thirdOrder_bounds_zero (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    feffermanSecoModel q 0 - ε * (0 : ℝ) ^ (5 / 3 : ℝ) ≤
      _root_.LiebThirring.atomicGroundStateEnergy q 0 ∧
    _root_.LiebThirring.hartreeFockGroundStateEnergy q 0 ≤
      feffermanSecoModel q 0 + ε * (0 : ℝ) ^ (5 / 3 : ℝ) := by
  have _ := hε
  simp [feffermanSecoModel_zero_right, _root_.LiebThirring.atomicGroundStateEnergy_zero,
    _root_.LiebThirring.hartreeFockGroundStateEnergy_zero,
    Real.zero_rpow (by norm_num : (5 / 3 : ℝ) ≠ 0)]

/-- **Sharpness of `0 < ε` in `feffermanSeco_atomic_thirdOrder_bounds`** (proved unconditionally
under standard Lean axioms using Lieb's variational principle): if $\varepsilon < 0$ and
$q \ge 1$, the two-sided asymptotic bound cannot hold eventually because
$E_{\mathrm{Q}}(q, Z) \le E_{\mathrm{HF}}(q, Z)$ forces $-2\varepsilon Z^{5/3} \le 0$ for all
large $Z$. -/
theorem not_feffermanSeco_thirdOrder_bounds_of_neg_eps {q : ℕ} (hq : 1 ≤ q) {ε : ℝ}
    (hε : ε < 0) :
    ¬ (∀ᶠ Z : ℕ in atTop,
      feffermanSecoModel q Z - ε * (Z : ℝ) ^ (5 / 3 : ℝ) ≤
        _root_.LiebThirring.atomicGroundStateEnergy q Z ∧
      _root_.LiebThirring.hartreeFockGroundStateEnergy q Z ≤
        feffermanSecoModel q Z + ε * (Z : ℝ) ^ (5 / 3 : ℝ)) := by
  intro hev
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let Z : ℕ := max N 1
  have hZN : N ≤ Z := le_max_left N 1
  have hZ1 : 1 ≤ Z := le_max_right N 1
  have ⟨hlow, hupp⟩ := hN Z hZN
  have hlvp := atomicGroundStateEnergy_le_hartreeFockGroundStateEnergy hq Z
  have hZ_pos : (0 : ℝ) < (Z : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hZ1)
  have hZ53_pos : 0 < (Z : ℝ) ^ (5 / 3 : ℝ) := Real.rpow_pos_of_pos hZ_pos _
  have hneg : ε * (Z : ℝ) ^ (5 / 3 : ℝ) < 0 := mul_neg_of_neg_of_pos hε hZ53_pos
  linarith

end ThirdOrderPillar

end PaperLib.LiebThirring

namespace LiebThirring

/-! ### 2. Classical Third-Order Asymptotics: Fefferman–Seco, Bach, and Siedentop -/

section Pillars

/-- **Fefferman–Seco (1990, Bull. Amer. Math. Soc. 23(2), 525–530; 1994, Adv. Math. 107(1),
1–188)**: For non-relativistic spin-$1/2$ neutral atoms ($q = 2$, kinetic energy
$T(\mathbf{p}) = \frac{1}{2}\mathbf{p}^2$), the quantum ground state energy satisfies
$$E_{\mathrm{Q}}(2, Z) = e_{\mathrm{TF}} Z^{7/3} + \frac{1}{2} Z^2 - c_{\mathrm{S}} Z^{5/3} +
  o(Z^{5/3}) \qquad (Z \to \infty).$$ -/
@[megatheorem_corollary]
theorem feffermanSeco_atomicGroundState_asymptotics :
    (fun Z : ℕ ↦ atomicGroundStateEnergy 2 Z -
      (thomasFermiHydrogenEnergy * (Z : ℝ) ^ (7 / 3 : ℝ) +
        (1 / 2 : ℝ) * (Z : ℝ) ^ 2 - schwingerConst * (Z : ℝ) ^ (5 / 3 : ℝ))) =o[atTop]
      fun Z : ℕ ↦ (Z : ℝ) ^ (5 / 3 : ℝ) := by
  refine (PaperLib.LiebThirring.atomicGroundStateEnergy_asymptotics_of_pos (q := 2)
    (by decide)).congr_left fun Z ↦ ?_
  rw [PaperLib.LiebThirring.feffermanSecoModel_two]

/-- **Bach (1993, Comm. Math. Phys. 155, 295–310)**: For every fixed spin multiplicity $q \ge 1$,
the neutral atomic quantum ground state energy agrees with the neutral Hartree–Fock ground state
energy up to $o(Z^{5/3})$ as $Z \to \infty$:
$$E_{\mathrm{Q}}(q, Z) - E_{\mathrm{HF}}(q, Z) = o(Z^{5/3}).$$ -/
@[megatheorem_corollary]
theorem bach_atomicGroundState_sub_hartreeFock_isLittleO {q : ℕ} (hq : 1 ≤ q) :
    (fun Z : ℕ ↦ atomicGroundStateEnergy q Z - hartreeFockGroundStateEnergy q Z) =o[atTop]
      fun Z : ℕ ↦ (Z : ℝ) ^ (5 / 3 : ℝ) := by
  have h := (PaperLib.LiebThirring.atomicGroundStateEnergy_asymptotics_of_pos hq).sub
    (PaperLib.LiebThirring.hartreeFockGroundStateEnergy_asymptotics_of_pos hq)
  refine h.congr_left fun Z ↦ ?_
  ring

/-- **Siedentop (2009, J. Phys. A 42, 085201, Satz 1; 2014, Springer, 207–217)**: For every fixed
spin multiplicity $q \ge 1$, the neutral atomic Müller ground state energy agrees with the neutral
Hartree–Fock ground state energy up to $o(Z^{5/3})$ as $Z \to \infty$:
$$E_{\mathrm{M}}(q, Z) - E_{\mathrm{HF}}(q, Z) = o(Z^{5/3}).$$ -/
theorem siedentop_muller_sub_hartreeFock_isLittleO {q : ℕ} (hq : 1 ≤ q) :
    (fun Z : ℕ ↦ mullerGroundStateEnergy q Z - hartreeFockGroundStateEnergy q Z) =o[atTop]
      fun Z : ℕ ↦ (Z : ℝ) ^ (5 / 3 : ℝ) :=
  PaperLib.Variational.muller_sub_hartreeFock_isLittleO hq

end Pillars

/-! ### 3. Corollaries of the Asymptotic Pillars -/

section PillarCorollaries

/-- For every fixed spin multiplicity $q \ge 1$, the quantum and Müller ground state energies agree
up to $o(Z^{5/3})$ as $Z \to \infty$. -/
@[megatheorem_corollary]
theorem atomicGroundStateEnergy_sub_mullerGroundStateEnergy_isLittleO {q : ℕ} (hq : 1 ≤ q) :
    (fun Z : ℕ ↦ atomicGroundStateEnergy q Z - mullerGroundStateEnergy q Z) =o[atTop]
      fun Z : ℕ ↦ (Z : ℝ) ^ (5 / 3 : ℝ) := by
  have h := (bach_atomicGroundState_sub_hartreeFock_isLittleO hq).sub
    (siedentop_muller_sub_hartreeFock_isLittleO hq)
  refine h.congr_left fun Z ↦ ?_
  ring

/-- **Hartree–Fock third-order energy asymptotics**: for spin-$1/2$ neutral atoms ($q = 2$),
$E_{\mathrm{HF}}(2, Z) = e_{\mathrm{TF}} Z^{7/3} + \frac{1}{2} Z^2 - c_{\mathrm{S}} Z^{5/3} +
o(Z^{5/3})$. -/
@[megatheorem_corollary]
theorem hartreeFockGroundStateEnergy_asymptotics :
    (fun Z : ℕ ↦ hartreeFockGroundStateEnergy 2 Z -
      (thomasFermiHydrogenEnergy * (Z : ℝ) ^ (7 / 3 : ℝ) +
        (1 / 2 : ℝ) * (Z : ℝ) ^ 2 - schwingerConst * (Z : ℝ) ^ (5 / 3 : ℝ))) =o[atTop]
      fun Z : ℕ ↦ (Z : ℝ) ^ (5 / 3 : ℝ) := by
  have h := feffermanSeco_atomicGroundState_asymptotics.sub
    (bach_atomicGroundState_sub_hartreeFock_isLittleO (q := 2) (by decide))
  refine h.congr_left fun Z ↦ ?_
  ring

/-- **Müller third-order energy asymptotics**: for spin-$1/2$ neutral atoms ($q = 2$),
$E_{\mathrm{M}}(2, Z) = e_{\mathrm{TF}} Z^{7/3} + \frac{1}{2} Z^2 - c_{\mathrm{S}} Z^{5/3} +
o(Z^{5/3})$. -/
@[megatheorem_corollary]
theorem mullerGroundStateEnergy_asymptotics :
    (fun Z : ℕ ↦ mullerGroundStateEnergy 2 Z -
      (thomasFermiHydrogenEnergy * (Z : ℝ) ^ (7 / 3 : ℝ) +
        (1 / 2 : ℝ) * (Z : ℝ) ^ 2 - schwingerConst * (Z : ℝ) ^ (5 / 3 : ℝ))) =o[atTop]
      fun Z : ℕ ↦ (Z : ℝ) ^ (5 / 3 : ℝ) := by
  have h := hartreeFockGroundStateEnergy_asymptotics.add
    (siedentop_muller_sub_hartreeFock_isLittleO (q := 2) (by decide))
  refine h.congr_left fun Z ↦ ?_
  ring

/-- **General sandwich asymptotics**: any neutral energy sequence `E : ℕ → ℝ` squeezed between
$E_{\mathrm{M}}(q, Z)$ and $E_{\mathrm{HF}}(q, Z)$ agrees with $E_{\mathrm{Q}}(q, Z)$ up to
$o(Z^{5/3})$ as $Z \to \infty$. -/
@[megatheorem_corollary]
theorem isLittleO_of_sandwiched_muller_hartreeFock {q : ℕ} (hq : 1 ≤ q) {E : ℕ → ℝ}
    (hle : ∀ Z : ℕ, mullerGroundStateEnergy q Z ≤ E Z ∧ E Z ≤ hartreeFockGroundStateEnergy q Z) :
    (fun Z : ℕ ↦ atomicGroundStateEnergy q Z - E Z) =o[atTop]
      fun Z : ℕ ↦ (Z : ℝ) ^ (5 / 3 : ℝ) := by
  have hgap : (fun Z : ℕ ↦ E Z - hartreeFockGroundStateEnergy q Z) =o[atTop]
      fun Z : ℕ ↦ (Z : ℝ) ^ (5 / 3 : ℝ) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [(siedentop_muller_sub_hartreeFock_isLittleO hq).def hc] with Z hZ
    rcases hle Z with ⟨hlow, hupp⟩
    have hneg1 : E Z - hartreeFockGroundStateEnergy q Z ≤ 0 := sub_nonpos.mpr hupp
    have hneg2 : mullerGroundStateEnergy q Z - hartreeFockGroundStateEnergy q Z ≤
        E Z - hartreeFockGroundStateEnergy q Z := sub_le_sub_right hlow _
    have hnorm : ‖E Z - hartreeFockGroundStateEnergy q Z‖ ≤
        ‖mullerGroundStateEnergy q Z - hartreeFockGroundStateEnergy q Z‖ := by
      rw [Real.norm_of_nonpos hneg1, Real.norm_of_nonpos (hneg2.trans hneg1)]
      linarith
    exact hnorm.trans hZ
  have hdiff := (bach_atomicGroundState_sub_hartreeFock_isLittleO hq).sub hgap
  refine hdiff.congr_left fun Z ↦ ?_
  ring

end PillarCorollaries

/-! ### 3. Unmarked Base Cases, Uniform Bounds, and Sharpness Counterexamples -/

section BaseCasesAndSharpness

/-- Base case at $Z = 0$: `E_Q(q, 0) - E_HF(q, 0) = 0` (proved under standard Lean axioms). -/
theorem atomicGroundStateEnergy_sub_hartreeFockGroundStateEnergy_zero (q : ℕ) :
    atomicGroundStateEnergy q 0 - hartreeFockGroundStateEnergy q 0 = 0 := by
  simp [atomicGroundStateEnergy_zero, hartreeFockGroundStateEnergy_zero]

/-- Base case at $Z = 0$: `E_M(q, 0) - E_HF(q, 0) = 0` (proved under standard Lean axioms). -/
theorem mullerGroundStateEnergy_sub_hartreeFockGroundStateEnergy_zero (q : ℕ) :
    mullerGroundStateEnergy q 0 - hartreeFockGroundStateEnergy q 0 = 0 := by
  simp [mullerGroundStateEnergy_zero, hartreeFockGroundStateEnergy_zero]

/-- Base case at $Z = 0$: exact equality in the Fefferman–Seco model expression
(proved under standard Lean axioms). -/
theorem feffermanSeco_model_zero :
    atomicGroundStateEnergy 2 0 =
      thomasFermiHydrogenEnergy * (0 : ℝ) ^ (7 / 3 : ℝ) +
        (1 / 2 : ℝ) * (0 : ℝ) ^ 2 - schwingerConst * (0 : ℝ) ^ (5 / 3 : ℝ) := by
  simp [atomicGroundStateEnergy_zero, Real.zero_rpow (by norm_num : (7 / 3 : ℝ) ≠ 0),
    Real.zero_rpow (by norm_num : (5 / 3 : ℝ) ≠ 0)]

/-- Unconditional $O(Z^3)$ growth bound on `E_M(q, Z) - E_HF(q, Z)` from the Hardy
semiboundedness estimate (proved under standard Lean axioms). -/
theorem mullerGroundStateEnergy_sub_hartreeFockGroundStateEnergy_isBigO_cube (q : ℕ) :
    (fun Z : ℕ ↦ mullerGroundStateEnergy q Z - hartreeFockGroundStateEnergy q Z) =O[atTop]
      fun Z : ℕ ↦ (Z : ℝ) ^ 3 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨6, eventually_atTop.mpr ⟨1, fun Z hZ ↦ ?_⟩⟩
  have hZ1 : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
  have h0_le : mullerGroundStateEnergy q Z ≤ hartreeFockGroundStateEnergy q Z :=
    mullerGroundStateEnergy_le_hartreeFockGroundStateEnergy q Z
  have hhf_nonpos : hartreeFockGroundStateEnergy q Z ≤ 0 := hartreeFockGroundStateEnergy_nonpos q Z
  have hm_ge : -(4 * (Z : ℝ) ^ 2 + 2) * (Z : ℝ) ≤ mullerGroundStateEnergy q Z := by
    rw [mullerGroundStateEnergy_def]
    refine le_csInf ⟨0, 0, isParticleBoundedDensityMatrix_zero (Nat.cast_nonneg Z),
      mullerEnergy_zero_op _⟩ ?_
    rintro _ ⟨γ, hγ, rfl⟩
    exact mullerEnergy_ge_of_isParticleBoundedDensityMatrix (Nat.cast_nonneg Z) hγ
  have habs : ‖mullerGroundStateEnergy q Z - hartreeFockGroundStateEnergy q Z‖ ≤
      (4 * (Z : ℝ) ^ 2 + 2) * (Z : ℝ) := by
    rw [Real.norm_of_nonpos (sub_nonpos.mpr h0_le)]
    linarith
  have hcube : (4 * (Z : ℝ) ^ 2 + 2) * (Z : ℝ) ≤ 6 * ‖(Z : ℝ) ^ 3‖ := by
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg ((Z : ℝ) - 1)]
  exact habs.trans hcube

/-- When spin multiplicity degenerates to `q = 0`, the neutral atomic ground state energy vanishes
identically for all `Z : ℕ` (proved under standard Lean axioms). -/
theorem atomicGroundStateEnergy_zero_spin (Z : ℕ) : atomicGroundStateEnergy 0 Z = 0 := by
  rcases Nat.eq_zero_or_pos Z with rfl | hZ
  · exact atomicGroundStateEnergy_zero 0
  · have hZ0 : (Fin Z → Fin 0) → False := fun s ↦ Fin.elim0 (s ⟨0, hZ⟩)
    have hempty : IsEmpty (ManyBodySpinConfig Z 0) := ⟨fun p ↦ hZ0 p.2⟩
    have hsub_lp : Subsingleton (ManyBodySpace Z 0) := ⟨fun f g ↦ Lp.ext (ae_of_all _ fun p ↦
      False.elim (hempty.false p))⟩
    have hsub : Subsingleton (AntisymmetricSpace Z 0) := ⟨fun x y ↦
      Subtype.ext (Subsingleton.elim x.val y.val)⟩
    have hspec : (atomicHamiltonian Z 0 (Z : ℝ)).spectrum = ∅ := by
      ext z
      simp only [LinearPMap.mem_spectrum_iff, Set.mem_empty_iff_false, iff_false, not_not]
      refine LinearPMap.IsResolventAt.mem_continuousResolventSet (R := (0 : _ →L[ℂ] _))
        (LinearPMap.isResolventAt_iff_forall_mem_graph.mpr ⟨fun y ↦ ?_, fun p _ ↦ ?_⟩)
      · have hy0 : y = 0 := Subsingleton.elim y 0
        rw [hy0, zero_apply, smul_zero, sub_zero]
        exact Submodule.zero_mem _
      · rw [zero_apply, Subsingleton.elim p.1 0]
    rw [atomicGroundStateEnergy_def, hspec, Set.image_empty, Real.sInf_empty]

/-- **Sharpness of spin multiplicity in Fefferman–Seco** (proved under standard Lean axioms):
when $q = 0$, the Fefferman–Seco expansion fails because `atomicGroundStateEnergy 0 Z = 0` while
`thomasFermiHydrogenEnergy < 0`. -/
theorem not_feffermanSeco_asymptotics_zero_spin :
    ¬ ((fun Z : ℕ ↦ atomicGroundStateEnergy 0 Z -
        (thomasFermiHydrogenEnergy * (Z : ℝ) ^ (7 / 3 : ℝ) +
          (1 / 2 : ℝ) * (Z : ℝ) ^ 2 - schwingerConst * (Z : ℝ) ^ (5 / 3 : ℝ))) =o[atTop]
        fun Z : ℕ ↦ (Z : ℝ) ^ (5 / 3 : ℝ)) := by
  intro ho
  have hev := ho.def (c := 1) one_pos
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let c : ℝ := -thomasFermiHydrogenEnergy
  have hc_pos : 0 < c := neg_pos.mpr thomasFermiHydrogenEnergy_neg
  let M : ℕ := max (max N 1) (Nat.ceil ((3 / (2 * c)) ^ 3) + 1)
  have hMN : N ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hM1)
  have hM_ge : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hM_bound : (3 / (2 * c)) ^ 3 < (M : ℝ) := by
    have hceil : (3 / (2 * c)) ^ 3 < (Nat.ceil ((3 / (2 * c)) ^ 3) + 1 : ℕ) := by
      have h1 := Nat.le_ceil ((3 / (2 * c)) ^ 3)
      push_cast; linarith
    exact hceil.trans_le (Nat.cast_le.mpr (le_max_right _ _))
  have hM13 : 3 / (2 * c) < (M : ℝ) ^ (1 / 3 : ℝ) := by
    have hnn : 0 ≤ 3 / (2 * c) := by positivity
    rw [← Real.rpow_natCast (3 / (2 * c)) 3] at hM_bound
    have hp := Real.rpow_lt_rpow (Real.rpow_nonneg hnn 3) hM_bound (by norm_num : (0 : ℝ) < 1 / 3)
    rw [← Real.rpow_mul hnn, show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
    exact hp
  have hc13 : (3 / 2 : ℝ) < c * (M : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 := (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hc_pos)).mp hM13
    linarith
  have hM53_pos : 0 < (M : ℝ) ^ (5 / 3 : ℝ) := Real.rpow_pos_of_pos hM_real_pos _
  have hM2_pos : 0 < (M : ℝ) ^ 2 := sq_pos_of_pos hM_real_pos
  have hM73_eq : (M : ℝ) ^ (7 / 3 : ℝ) = (M : ℝ) ^ 2 * (M : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_add hM_real_pos]; norm_num
  have hM53_le_M2 : (M : ℝ) ^ (5 / 3 : ℝ) ≤ (M : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast (M : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hM_ge (by norm_num)
  have hlead : (3 / 2 : ℝ) * (M : ℝ) ^ 2 < c * (M : ℝ) ^ (7 / 3 : ℝ) := by
    rw [hM73_eq]
    calc (3 / 2 : ℝ) * (M : ℝ) ^ 2
        < (c * (M : ℝ) ^ (1 / 3 : ℝ)) * (M : ℝ) ^ 2 := mul_lt_mul_of_pos_right hc13 hM2_pos
      _ = c * ((M : ℝ) ^ 2 * (M : ℝ) ^ (1 / 3 : ℝ)) := by ring
  have hpos_val : (M : ℝ) ^ (5 / 3 : ℝ) < c * (M : ℝ) ^ (7 / 3 : ℝ) - (1 / 2 : ℝ) * (M : ℝ) ^ 2 +
      schwingerConst * (M : ℝ) ^ (5 / 3 : ℝ) := by
    have hschw : 0 < schwingerConst * (M : ℝ) ^ (5 / 3 : ℝ) :=
      mul_pos schwingerConst_pos hM53_pos
    linarith
  have hbound := hN M hMN
  rw [atomicGroundStateEnergy_zero_spin, zero_sub, norm_neg, Real.norm_of_nonneg hM53_pos.le,
    one_mul] at hbound
  have hval_eq : thomasFermiHydrogenEnergy * (M : ℝ) ^ (7 / 3 : ℝ) +
      (1 / 2 : ℝ) * (M : ℝ) ^ 2 - schwingerConst * (M : ℝ) ^ (5 / 3 : ℝ) =
      -(c * (M : ℝ) ^ (7 / 3 : ℝ) - (1 / 2 : ℝ) * (M : ℝ) ^ 2 +
        schwingerConst * (M : ℝ) ^ (5 / 3 : ℝ)) := by
    dsimp [c]; ring
  have hpos_rhs : 0 < c * (M : ℝ) ^ (7 / 3 : ℝ) - (1 / 2 : ℝ) * (M : ℝ) ^ 2 +
      schwingerConst * (M : ℝ) ^ (5 / 3 : ℝ) := hM53_pos.trans hpos_val
  rw [hval_eq, norm_neg, Real.norm_of_nonneg hpos_rhs.le] at hbound
  linarith

private lemma exchangeEnergyENorm_pos_of_norm_one {q : ℕ}
    (Ψ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) (hΨ : ‖Ψ‖ = 1) :
    0 < exchangeEnergyENorm (rankOne ℂ Ψ Ψ) := by
  let μq := spinMeasure (EuclideanSpace ℝ (Fin 3)) q
  let ν := μq.prod μq
  have hmeas_num : AEMeasurable (fun p : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ×
      SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦
      ENNReal.ofReal (‖Ψ p.1‖ ^ 2 * ‖Ψ p.2‖ ^ 2)) ν := by
    have h1 := ((Lp.aestronglyMeasurable Ψ).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := μq) (ν := μq))).norm.pow 2
    have h2 := ((Lp.aestronglyMeasurable Ψ).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := μq) (ν := μq))).norm.pow 2
    exact (h1.aemeasurable.mul h2.aemeasurable).ennreal_ofReal
  have hmeas_div : AEMeasurable (fun p : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ×
      SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦
      ENNReal.ofReal (‖Ψ p.1‖ ^ 2 * ‖Ψ p.2‖ ^ 2) / ENNReal.ofReal ‖p.1.1 - p.2.1‖) ν :=
    hmeas_num.div
      (((continuous_fst.fst.sub continuous_snd.fst).norm).measurable.ennreal_ofReal.aemeasurable)
  have hprod_int : (∫⁻ p, ENNReal.ofReal (‖Ψ p.1‖ ^ 2 * ‖Ψ p.2‖ ^ 2) ∂ν) = 1 := by
    have hcongr : (fun p : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ×
        SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦
        ENNReal.ofReal (‖Ψ p.1‖ ^ 2 * ‖Ψ p.2‖ ^ 2)) =
        fun p ↦ ‖Ψ p.1‖ₑ ^ 2 * ‖Ψ p.2‖ₑ ^ 2 := by
      ext p
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm]
    have hnorm_sq : (∫⁻ x, ‖Ψ x‖ₑ ^ 2 ∂μq) = 1 := by
      have h1 : RCLike.re ⟪Ψ, Ψ⟫_ℂ = ‖Ψ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) Ψ
      rw [L2.inner_def, ← integral_re (L2.integrable_inner Ψ Ψ)] at h1
      have h2 : ∫ x, ‖Ψ x‖ ^ 2 ∂μq =
          ∫ x, RCLike.re ⟪Ψ x, Ψ x⟫_ℂ ∂spinMeasure (EuclideanSpace ℝ (Fin 3)) q :=
        integral_congr_ae (.of_forall fun x ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) (Ψ x)).symm)
      have hint_eq : ∫ x, ‖Ψ x‖ ^ 2 ∂μq = 1 := by rw [h2, h1, hΨ, one_pow]
      rw [← ENNReal.ofReal_one, ← hint_eq,
        ofReal_integral_eq_lintegral_ofReal (Lp.memLp Ψ).norm.integrable_sq
          (.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun x ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hae_m : AEMeasurable (fun x : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦
        ‖Ψ x‖ₑ ^ 2) μq :=
      (Lp.aestronglyMeasurable Ψ).eNorm.pow_const 2
    rw [hcongr, lintegral_prod_mul hae_m hae_m, hnorm_sq, one_mul]
  have h_pos_lint : 0 < ∫⁻ p, ENNReal.ofReal (‖Ψ p.1‖ ^ 2 * ‖Ψ p.2‖ ^ 2) /
      ENNReal.ofReal ‖p.1.1 - p.2.1‖ ∂ν := by
    rw [pos_iff_ne_zero]
    intro hzero
    rw [lintegral_eq_zero_iff' hmeas_div] at hzero
    have hae0 : (fun p : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ×
        SpinSpace (EuclideanSpace ℝ (Fin 3)) q ↦
        ENNReal.ofReal (‖Ψ p.1‖ ^ 2 * ‖Ψ p.2‖ ^ 2)) =ᵐ[ν] 0 := by
      filter_upwards [hzero] with p hp
      rcases ENNReal.div_eq_zero_iff.mp hp with h1 | h2
      · exact h1
      · exact False.elim (ENNReal.ofReal_ne_top h2)
    have h1 := lintegral_congr_ae hae0
    simp only [hprod_int, Pi.zero_apply, lintegral_zero] at h1
    exact one_ne_zero h1
  rw [exchangeEnergyENorm_rankOne_self]
  exact ENNReal.mul_pos (by simp) h_pos_lint.ne'

private lemma kineticEnergyENorm_zero_op {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    kineticEnergyENorm (0 : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) = 0 := by
  have hquad0 (ψ : Lp ℂ 2 (volume : Measure E)) :
      HasSum (fun _ : ℕ ↦ (0 : ℝ) * ‖⟪(0 : Lp ℂ 2 (volume : Measure E)), ψ⟫_ℂ‖ ^ 2)
        (⟪ψ, (0 : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) ψ⟫_ℂ).re := by
    simp [hasSum_zero]
  rw [kineticEnergyENorm_eq_tsum_fourier (γ := 0) le_rfl (by simp) (fun _ ↦ le_rfl)
    (fun _ h ↦ absurd rfl h) (fun _ _ _ ↦ by simp) hquad0]
  simp

private lemma exchangeEnergyENorm_smul_of_nonneg {q : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (A : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) :
    exchangeEnergyENorm ((c : ℂ) • A) = ENNReal.ofReal (c ^ 2) * exchangeEnergyENorm A := by
  let ν := (spinMeasure (EuclideanSpace ℝ (Fin 3)) q).prod
    (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)
  rw [exchangeEnergyENorm_def, exchangeEnergyENorm_def, hilbertSchmidtKernel_smul]
  have hae : (fun p ↦ ENNReal.ofReal (‖((c : ℂ) • hilbertSchmidtKernel A) p‖ ^ 2) /
        ENNReal.ofReal ‖p.1.1 - p.2.1‖) =ᵐ[ν]
      fun p ↦ ENNReal.ofReal (c ^ 2) *
        (ENNReal.ofReal (‖hilbertSchmidtKernel A p‖ ^ 2) / ENNReal.ofReal ‖p.1.1 - p.2.1‖) := by
    filter_upwards [Lp.coeFn_smul (c : ℂ) (hilbertSchmidtKernel A)] with p hp
    rw [hp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc,
      mul_pow, ENNReal.ofReal_mul (sq_nonneg c), div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ring

private lemma kineticEnergyENorm_smul_rankOne_ne_top
    {ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))}
    (hψ_norm : ‖ψ‖ = 1) (hψ_kin_lt : kineticEnergyENorm (rankOne ℂ ψ ψ) < ∞)
    {c : ℝ} (hc : 0 ≤ c) :
    kineticEnergyENorm ((c : ℂ) • rankOne ℂ ψ ψ) ≠ ∞ := by
  let γ₁ := rankOne ℂ ψ ψ
  let ξ_seq : ℕ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    fun n ↦ if n = 0 then ψ else 0
  let lam_seq : ℕ → ℝ := fun n ↦ if n = 0 then c else 0
  let lam₁ : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
  have hξ_orth (i j : ℕ) (hij : i ≠ j) : ⟪ξ_seq i, ξ_seq j⟫_ℂ = 0 := by
    dsimp [ξ_seq]; split_ifs with hi hj
    · exact absurd (hi.trans hj.symm) hij
    · simp
    · simp
    · simp
  have hnorm_of (s : ℕ → ℝ) (n : ℕ) (hn : s n ≠ 0) (hs : s n ≠ 0 → n = 0) : ‖ξ_seq n‖ = 1 := by
    rw [hs hn]; simp [ξ_seq, hψ_norm]
  have hγ₁_pos : 0 ≤ γ₁ := nonneg_iff_isPositive.mpr (isPositive_rankOne_self ψ)
  have hγ₁_nuc : γ₁.nuclearENorm = 1 := by
    rw [nuclearENorm_rankOne, ← ofReal_norm, hψ_norm, ENNReal.ofReal_one, one_mul]
  have hc_pos : 0 ≤ (c : ℂ) • γ₁ := by
    rw [nonneg_iff_isPositive]
    exact (nonneg_iff_isPositive.mp hγ₁_pos).smul_of_nonneg ((RCLike.ofReal_nonneg (K := ℂ)).mpr hc)
  have hc_tr : ((c : ℂ) • γ₁).nuclearENorm ≠ ∞ := by
    rw [nuclearENorm_smul]
    exact ENNReal.mul_ne_top eNorm_ne_top (by rw [hγ₁_nuc]; exact ENNReal.one_ne_top)
  have hquad_c (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
      HasSum (fun n ↦ lam_seq n * ‖⟪ξ_seq n, f⟫_ℂ‖ ^ 2) (⟪f, ((c : ℂ) • γ₁) f⟫_ℂ).re := by
    have hre : (⟪f, ((c : ℂ) • γ₁) f⟫_ℂ).re = c * ‖⟪ψ, f⟫_ℂ‖ ^ 2 := by
      rw [smul_apply, inner_smul_right, rankOne_apply, inner_smul_right,
        ← inner_conj_symm ψ f, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re, RCLike.norm_conj]
    rw [hre]
    convert hasSum_ite_eq 0 (c * ‖⟪ψ, f⟫_ℂ‖ ^ 2) with n
    dsimp [lam_seq, ξ_seq]; split_ifs <;> simp
  have hquad_1 (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
      HasSum (fun n ↦ lam₁ n * ‖⟪ξ_seq n, f⟫_ℂ‖ ^ 2) (⟪f, γ₁ f⟫_ℂ).re := by
    have hre : (⟪f, γ₁ f⟫_ℂ).re = ‖⟪ψ, f⟫_ℂ‖ ^ 2 := by
      rw [rankOne_apply, inner_smul_right, ← inner_conj_symm ψ f, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re, RCLike.norm_conj]
    rw [hre]
    convert hasSum_ite_eq 0 (‖⟪ψ, f⟫_ℂ‖ ^ 2) with n
    dsimp [lam₁, ξ_seq]; split_ifs <;> simp
  have hkin1 := kineticEnergyENorm_eq_tsum_fourier hγ₁_pos
    (by rw [hγ₁_nuc]; exact ENNReal.one_ne_top)
    (fun n ↦ by dsimp [lam₁]; split_ifs <;> norm_num)
    (fun n hn ↦ hnorm_of lam₁ n hn fun h ↦ by
      dsimp [lam₁] at h; split_ifs at h with hz; exacts [hz, absurd rfl h])
    hξ_orth hquad_1
  rw [tsum_eq_single 0 (fun n hn ↦ by simp [lam₁, hn])] at hkin1
  dsimp [lam₁, ξ_seq] at hkin1
  simp only [ENNReal.ofReal_one, one_mul] at hkin1
  rw [kineticEnergyENorm_eq_tsum_fourier hc_pos hc_tr
    (fun n ↦ by dsimp [lam_seq]; split_ifs <;> [exact hc; exact le_rfl])
    (fun n hn ↦ hnorm_of lam_seq n hn fun h ↦ by
      dsimp [lam_seq] at h; split_ifs at h with hz; exacts [hz, absurd rfl h])
    hξ_orth hquad_c, tsum_eq_single 0 (fun n hn ↦ by simp [lam_seq, hn])]
  dsimp [lam_seq, ξ_seq]
  rw [← hkin1]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hψ_kin_lt.ne

private lemma spinDiagonalBlock_smul {q : ℕ} (σ : Fin q) (c : ℂ)
    (A : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) :
    spinDiagonalBlock σ (c • A) = c • spinDiagonalBlock σ A := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [spinDiagonalBlock_def, comp_apply, smul_apply, map_smul]

private lemma rankOne_idem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Ψ : H} (hΨ : ‖Ψ‖ = 1) : rankOne ℂ Ψ Ψ ∘L rankOne ℂ Ψ Ψ = rankOne ℂ Ψ Ψ := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [comp_apply, rankOne_apply, rankOne_apply, inner_smul_right,
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hΨ]
  simp

private lemma rankOne_sharpness_witness {q : ℕ} (hq : 1 ≤ q) (Z : ℝ)
    (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    (hψ_norm : ‖ψ‖ = 1) (hψ_kin_lt : kineticEnergyENorm (rankOne ℂ ψ ψ) < ∞) :
    ∃ γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
        Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q),
      0 ≤ γ ∧ ¬ γ ≤ 1 ∧ γ.nuclearENorm ≠ ∞ ∧ spinKineticEnergyENorm γ ≠ ∞ ∧
        exchangeEnergyENorm γ ≠ ∞ ∧ exchangeEnergyENorm γ.posSqrt ≠ ∞ ∧
        hartreeFockEnergy Z γ < mullerEnergy Z γ := by
  let γ₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) := rankOne ℂ ψ ψ
  let σ₀ : Fin q := ⟨0, hq⟩
  let Ψ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) := spinEmbedCLM σ₀ ψ
  have hΨ_norm : ‖Ψ‖ = 1 := by rw [norm_spinEmbedCLM_apply, hψ_norm]
  let P : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) := rankOne ℂ Ψ Ψ
  have hP_pos : 0 ≤ P := nonneg_iff_isPositive.mpr (isPositive_rankOne_self Ψ)
  have hP_le : P ≤ 1 := by
    rw [ContinuousLinearMap.le_def, isPositive_iff_complex]; intro g
    have hinner : ⟪(1 - P) g, g⟫_ℂ = ((‖g‖ ^ 2 - ‖⟪Ψ, g⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [sub_apply, one_apply_eq_self, inner_sub_left, inner_self_eq_norm_sq_to_K,
        rankOne_apply, inner_smul_left, Complex.conj_mul']; push_cast; rfl
    rw [hinner, RCLike.re_to_complex, Complex.ofReal_re]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) Ψ g; rw [hΨ_norm, one_mul] at hcs
    exact ⟨rfl, by nlinarith [norm_nonneg ⟪Ψ, g⟫_ℂ, norm_nonneg g]⟩
  have hP_nuc : P.nuclearENorm = 1 := by
    rw [nuclearENorm_rankOne, ← ofReal_norm, hΨ_norm, ENNReal.ofReal_one, one_mul]
  have hP_tr : P.nuclearENorm ≠ ∞ := by rw [hP_nuc]; exact ENNReal.one_ne_top
  have hblock_self : spinDiagonalBlock σ₀ P = γ₁ := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    simp only [spinDiagonalBlock_def, P, γ₁, comp_apply, rankOne_apply, map_smul, Ψ,
      spinSliceCLM_spinEmbedCLM_self]
    rw [← adjoint_inner_left, adjoint_spinEmbedCLM, spinSliceCLM_spinEmbedCLM_self]
  have hblock_ne {σ : Fin q} (hσ : σ ≠ σ₀) : spinDiagonalBlock σ P = 0 := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    simp only [spinDiagonalBlock_def, P, comp_apply, rankOne_apply, map_smul, Ψ,
      spinSliceCLM_spinEmbedCLM_of_ne hσ, smul_zero, zero_apply]
  let γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) := ((2 : ℝ) : ℂ) • P
  have hγ_pos : 0 ≤ γ := by
    rw [nonneg_iff_isPositive]
    exact (nonneg_iff_isPositive.mp hP_pos).smul_of_nonneg
      ((RCLike.ofReal_nonneg (K := ℂ)).mpr (by norm_num))
  have hPΨ : P Ψ = Ψ := by
    dsimp only [P]
    rw [rankOne_apply, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hΨ_norm]
    simp
  have hγ_not_le : ¬ γ ≤ 1 := by
    intro hle
    have hinner := ((isPositive_iff_complex (1 - γ)).mp
      (ContinuousLinearMap.le_def.mp hle) Ψ).2
    have hval : (⟪(1 - γ) Ψ, Ψ⟫_ℂ).re = -1 := by
      rw [sub_apply, one_apply_eq_self, show γ Ψ = ((2 : ℝ) : ℂ) • P Ψ from rfl, hPΨ,
        inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hΨ_norm]
      simp
      norm_num
    rw [RCLike.re_to_complex, hval] at hinner
    linarith
  have hγ_nuc : γ.nuclearENorm ≠ ∞ := by
    dsimp only [γ]
    rw [nuclearENorm_smul]
    exact ENNReal.mul_ne_top eNorm_ne_top hP_tr
  have hblock_γ_self : spinDiagonalBlock σ₀ γ = ((2 : ℝ) : ℂ) • γ₁ := by
    dsimp only [γ]
    rw [spinDiagonalBlock_smul, hblock_self]
  have hblock_γ_ne {σ : Fin q} (hσ : σ ≠ σ₀) : spinDiagonalBlock σ γ = 0 := by
    dsimp only [γ]
    rw [spinDiagonalBlock_smul, hblock_ne hσ]
    exact ContinuousLinearMap.ext fun f ↦ by simp
  have hγ_kin : spinKineticEnergyENorm γ ≠ ∞ := by
    rw [spinKineticEnergyENorm_def]
    refine ENNReal.mul_ne_top (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)) ?_
    rw [Finset.sum_eq_single σ₀ (fun σ _ hσ ↦ by rw [hblock_γ_ne hσ, kineticEnergyENorm_zero_op])
      (fun h ↦ absurd (Finset.mem_univ σ₀) h), hblock_γ_self]
    exact kineticEnergyENorm_smul_rankOne_ne_top hψ_norm hψ_kin_lt (by norm_num)
  have hP_kin : spinKineticEnergyENorm P ≠ ∞ := by
    rw [spinKineticEnergyENorm_def]
    refine ENNReal.mul_ne_top (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)) ?_
    rw [Finset.sum_eq_single σ₀ (fun σ _ hσ ↦ by rw [hblock_ne hσ, kineticEnergyENorm_zero_op])
      (fun h ↦ absurd (Finset.mem_univ σ₀) h), hblock_self]
    exact hψ_kin_lt.ne
  have hP_adm : IsAdmissibleDensityMatrix P :=
    (isAdmissibleDensityMatrix_iff P).mpr ⟨hP_pos, hP_le, hP_tr, hP_kin⟩
  have hP_ex_ne : exchangeEnergyENorm P ≠ ∞ := exchangeEnergyENorm_self_ne_top hP_adm
  have hP_ex_pos : 0 < exchangeEnergy P := by
    rw [exchangeEnergy_def]
    exact ENNReal.toReal_pos (exchangeEnergyENorm_pos_of_norm_one Ψ hΨ_norm).ne' hP_ex_ne
  have hP_idem : P ∘L P = P := rankOne_idem hΨ_norm
  have hγ_sqrt : γ.posSqrt = (Real.sqrt 2 : ℂ) • P := by
    refine ((eq_posSqrt_iff hγ_pos).mpr ⟨?_, ?_⟩).symm
    · rw [nonneg_iff_isPositive]
      exact (nonneg_iff_isPositive.mp hP_pos).smul_of_nonneg
        ((RCLike.ofReal_nonneg (K := ℂ)).mpr (Real.sqrt_nonneg 2))
    · refine ContinuousLinearMap.ext fun f ↦ ?_
      rw [comp_apply, smul_apply, smul_apply, map_smul, smul_smul,
        ← comp_apply (g := P) (f := P), hP_idem, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num)]
      rfl
  have hγ_ex_eq : exchangeEnergyENorm γ = ENNReal.ofReal 4 * exchangeEnergyENorm P := by
    dsimp only [γ]
    rw [exchangeEnergyENorm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) P,
      show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hsqrt_ex_eq : exchangeEnergyENorm γ.posSqrt = ENNReal.ofReal 2 * exchangeEnergyENorm P := by
    rw [hγ_sqrt, exchangeEnergyENorm_smul_of_nonneg (Real.sqrt_nonneg 2) P,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hγ_ex_ne : exchangeEnergyENorm γ ≠ ∞ := by
    rw [hγ_ex_eq]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP_ex_ne
  have hsqrt_ex_ne : exchangeEnergyENorm γ.posSqrt ≠ ∞ := by
    rw [hsqrt_ex_eq]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP_ex_ne
  have hγ_ex_real : exchangeEnergy γ = 4 * exchangeEnergy P := by
    rw [exchangeEnergy_def, exchangeEnergy_def, hγ_ex_eq, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num)]
  have hsqrt_ex_real : exchangeEnergy γ.posSqrt = 2 * exchangeEnergy P := by
    rw [exchangeEnergy_def, exchangeEnergy_def, hsqrt_ex_eq, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num)]
  refine ⟨γ, hγ_pos, hγ_not_le, hγ_nuc, hγ_kin, hγ_ex_ne, hsqrt_ex_ne, ?_⟩
  rw [hartreeFockEnergy_def, mullerEnergy_def, hγ_ex_real, hsqrt_ex_real]
  linarith

/-- **Sharpness of Pauli exclusion `γ ≤ 1` for the Müller–Hartree–Fock ordering** (proved under
standard Lean axioms): for every spin multiplicity $q \ge 1$ and nuclear charge $Z \in \mathbb{R}$,
when the operator bound $\gamma \le 1$ is dropped from `IsAdmissibleDensityMatrix`, there exists
a positive trace-class finite-kinetic-energy operator $\gamma$ on
$L^2(\mathbb{R}^3 \times \mathrm{Fin}\,q; \mathbb{C})$ with finite exchange energies and
$\neg (\gamma \le 1)$ such that
$$\mathcal{E}_Z^{\mathrm{HF}}(\gamma) < \mathcal{E}_Z^{\mathrm{M}}(\gamma).$$ -/
theorem exists_hartreeFockEnergy_lt_mullerEnergy_of_not_le_one {q : ℕ} (hq : 1 ≤ q) (Z : ℝ) :
    ∃ γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
        Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q),
      0 ≤ γ ∧ ¬ γ ≤ 1 ∧ γ.nuclearENorm ≠ ∞ ∧ spinKineticEnergyENorm γ ≠ ∞ ∧
        exchangeEnergyENorm γ ≠ ∞ ∧ exchangeEnergyENorm γ.posSqrt ≠ ∞ ∧
        hartreeFockEnergy Z γ < mullerEnergy Z γ := by
  let ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    w12ToL2 (TauCeti.W12Complex.mk (gaussianW1p (EuclideanSpace ℝ (Fin 3))) 0)
  have hγ₁_spec := gaussian_densityMatrix_spec (E := EuclideanSpace ℝ (Fin 3))
  have hγ₁_def : gaussianDensityMatrix (EuclideanSpace ℝ (Fin 3)) = rankOne ℂ ψ ψ :=
    gaussianDensityMatrix_def (E := EuclideanSpace ℝ (Fin 3))
  have hψ_norm : ‖ψ‖ = 1 := by
    have hnuc : (rankOne ℂ ψ ψ).nuclearENorm = 1 := by rw [← hγ₁_def]; exact hγ₁_spec.2.2.1
    rw [nuclearENorm_rankOne, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← sq,
      ← ENNReal.ofReal_one, ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) zero_le_one] at hnuc
    have hfact : (‖ψ‖ - 1) * (‖ψ‖ + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfact with h0 | h0
    · linarith
    · linarith [norm_nonneg ψ]
  have hψ_kin : kineticEnergyENorm (rankOne ℂ ψ ψ) < ∞ := by
    rw [← hγ₁_def]; exact hγ₁_spec.2.2.2.1.lt_top
  exact rankOne_sharpness_witness hq Z ψ hψ_norm hψ_kin

end BaseCasesAndSharpness

end LiebThirring

end
