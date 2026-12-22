module

public import PaperLib.RepresentationTheory.HeckeAlgebra.QuiverHecke.DividedDifference
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.RingTheory.PowerSeries.Geometric.Subst

/-!
# Bivariate Double-Schubert Rings, Positivity Subsemirings, and the Cauchy–Molev–Sagan Identity

Permutation-free algebraic and combinatorial infrastructure for double Schubert polynomials and
factorial elementary symmetric polynomials in $R[x; y] = (R[y])[x]$ (`DoublePoly R`):

* **Bivariate ring, specializations, and divided differences**: outer variables `xPoly i`, inner
  variables `yPoly j`, diagonal evaluation `evalDiag` ($x_i \mapsto y_i$), constant-coefficient
  evaluation `evalCoeffZero` ($y_j \mapsto 0$), sorted variable substitution `substSubvars R A`,
  and natural-indexed adjacent divided differences `adjNatDivDiff`.
* **Positivity subsemirings**: the linear-difference subsemiring `diffSubsemiring`
  ($\mathcal{C}^+(x; y)$) and Graham-nonnegative subsemiring `grahamSubsemiring`
  ($\mathcal{G}^+(y)$), coefficient nonnegativity under `evalCoeffZero`, and positive/negative
  membership witnesses.
* **Cauchy expansion and Molev–Sagan column formula**: prefix elementary and negated complete
  homogeneous symmetric polynomials (`esymmPrefix`, `hsymmNegPrefix`), linear factorial products
  `linearFactElem`, the Cauchy convolution `cauchyElemSum`, and the Molev–Sagan monotone column sum
  `molevSaganElemSum`, together with `cauchyElemSum_eq_molevSaganElemSum`, diagonal vanishing
  `evalDiag_cauchyElemSum`, divided-difference action `adjNatDivDiff_cauchyElemSum`, and
  substitution positivity in `diffSubsemiring` and `grahamSubsemiring`.

## Main declarations

* `Combinatorics.DoubleSchubert.DoublePoly`, `Combinatorics.DoubleSchubert.xPoly`,
  `Combinatorics.DoubleSchubert.yPoly`, `Combinatorics.DoubleSchubert.evalDiag`,
  `Combinatorics.DoubleSchubert.evalCoeffZero`, `Combinatorics.DoubleSchubert.substSubvars`,
  `Combinatorics.DoubleSchubert.adjNatDivDiff`.
* `Combinatorics.DoubleSchubert.diffSubsemiring`,
  `Combinatorics.DoubleSchubert.grahamSubsemiring`,
  `Combinatorics.DoubleSchubert.X_sub_X_mem_grahamSubsemiring`,
  `Combinatorics.DoubleSchubert.coeff_evalCoeffZero_nonneg_of_mem_diffSubsemiring`.
* `Combinatorics.DoubleSchubert.esymmPrefix`, `Combinatorics.DoubleSchubert.hsymmNegPrefix`,
  `Combinatorics.DoubleSchubert.linearFactElem`, `Combinatorics.DoubleSchubert.cauchyElemSum`,
  `Combinatorics.DoubleSchubert.molevSaganElemSum`,
  `Combinatorics.DoubleSchubert.cauchyElemSum_eq_molevSaganElemSum`,
  `Combinatorics.DoubleSchubert.evalDiag_cauchyElemSum`,
  `Combinatorics.DoubleSchubert.adjNatDivDiff_cauchyElemSum`,
  `Combinatorics.DoubleSchubert.substSubvars_molevSaganElemSum_mem_diffSubsemiring`,
  `Combinatorics.DoubleSchubert.evalDiag_substSubvars_molevSaganElemSum_mem_grahamSubsemiring`.
-/

@[expose] public section

namespace Combinatorics.DoubleSchubert

/-- The bivariate polynomial ring $R[x; y] = (R[y])[x]$ in countably many outer variables $x_i$
and inner coefficient variables $y_j$ ($i, j \in \mathbb{N}$). -/
abbrev DoublePoly (R : Type*) [CommSemiring R] : Type _ := MvPolynomial ℕ (MvPolynomial ℕ R)

section DoublePolySemiring

variable {R : Type*} [CommSemiring R]

/-- The outer variable $x_i \in R[x; y]$ ($i \in \mathbb{N}$). -/
noncomputable def xPoly (i : ℕ) : DoublePoly R := MvPolynomial.X i

lemma xPoly_def (i : ℕ) : (xPoly i : DoublePoly R) = MvPolynomial.X i := rfl

/-- The inner coefficient variable $y_j \in R[x; y]$ ($j \in \mathbb{N}$). -/
noncomputable def yPoly (j : ℕ) : DoublePoly R := MvPolynomial.C (MvPolynomial.X j)

lemma yPoly_def (j : ℕ) : (yPoly j : DoublePoly R) = MvPolynomial.C (MvPolynomial.X j) := rfl

@[simp] lemma vars_yPoly (j : ℕ) : (yPoly j : DoublePoly R).vars = ∅ := MvPolynomial.vars_C

@[simp] lemma rename_xPoly (e : ℕ ≃ ℕ) (i : ℕ) :
    MvPolynomial.rename e (xPoly i : DoublePoly R) = xPoly (e i) := MvPolynomial.rename_X e i

@[simp] lemma rename_yPoly (e : ℕ ≃ ℕ) (j : ℕ) :
    MvPolynomial.rename e (yPoly j : DoublePoly R) = yPoly j :=
  MvPolynomial.rename_C e (MvPolynomial.X j)

private lemma mem_vars_xPoly {i x : ℕ} (hx : x ∈ (xPoly (R := R) i).vars) : x = i := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (xPoly (R := R) i) 0, MvPolynomial.vars_0] at hx
    exact False.elim (Finset.notMem_empty x hx)
  · exact Finset.mem_singleton.mp (by rwa [xPoly_def, MvPolynomial.vars_X] at hx)

variable (R) in
/-- Diagonal evaluation $R[x; y] \to R[y]$ specializing $x_i \mapsto y_i$ for all $i \in \mathbb{N}$
as an $R[y]$-algebra homomorphism. -/
noncomputable def evalDiag : DoublePoly R →ₐ[MvPolynomial ℕ R] MvPolynomial ℕ R :=
  MvPolynomial.aeval MvPolynomial.X

variable (R) in
lemma evalDiag_def : evalDiag R = MvPolynomial.aeval MvPolynomial.X := rfl

@[simp, grind =] lemma evalDiag_xPoly (i : ℕ) : evalDiag R (xPoly i) = MvPolynomial.X i := by
  simp [evalDiag_def, xPoly_def]

@[simp, grind =] lemma evalDiag_yPoly (j : ℕ) : evalDiag R (yPoly j) = MvPolynomial.X j := by
  simp [evalDiag_def, yPoly_def]

/-- `evalDiag R` maps constant polynomials in $R[y]$ directly to $R[y]$. -/
lemma evalDiag_C (q : MvPolynomial ℕ R) : evalDiag R (MvPolynomial.C q) = q := by
  simp [evalDiag_def]

variable (R) in
/-- Constant-coefficient specialization $R[x; y] \to R[x]$ setting $y_j \mapsto 0$ for all
$j \in \mathbb{N}$. -/
noncomputable def evalCoeffZero : DoublePoly R →+* MvPolynomial ℕ R :=
  MvPolynomial.map (MvPolynomial.eval (fun _ ↦ (0 : R)))

variable (R) in
lemma evalCoeffZero_def :
    evalCoeffZero R = MvPolynomial.map (MvPolynomial.eval (fun _ ↦ (0 : R))) := rfl

@[simp, grind =] lemma evalCoeffZero_xPoly (i : ℕ) :
    evalCoeffZero R (xPoly i) = MvPolynomial.X i := by simp [evalCoeffZero_def, xPoly_def]

@[simp, grind =] lemma evalCoeffZero_yPoly (j : ℕ) : evalCoeffZero R (yPoly j) = 0 := by
  simp [evalCoeffZero_def, yPoly_def]

@[simp] lemma evalCoeffZero_C (q : MvPolynomial ℕ R) :
    evalCoeffZero R (MvPolynomial.C q) = MvPolynomial.C (MvPolynomial.eval (fun _ ↦ 0) q) := by
  simp [evalCoeffZero_def]

variable (R) in
/-- Sorted outer-variable substitution $R[x; y] \to R[x; y]$ sending $x_i \mapsto x_{b_i}$ for
$i < |A|$ and $x_i \mapsto 0$ for $i \ge |A|$, where $A = \{b_0 < \dots < b_{|A|-1}\}$. -/
noncomputable def substSubvars (A : Finset ℕ) : DoublePoly R →ₐ[MvPolynomial ℕ R] DoublePoly R :=
  MvPolynomial.aeval (fun i : ℕ ↦
    if hi : i < A.card then xPoly (A.orderEmbOfFin rfl ⟨i, hi⟩) else 0)

variable (R) in
lemma substSubvars_def (A : Finset ℕ) :
    substSubvars R A = MvPolynomial.aeval (fun i : ℕ ↦
      if hi : i < A.card then xPoly (A.orderEmbOfFin rfl ⟨i, hi⟩) else 0) := rfl

@[simp, grind =] lemma substSubvars_xPoly_of_lt {A : Finset ℕ} {i : ℕ} (hi : i < A.card) :
    substSubvars R A (xPoly i) = xPoly (A.orderEmbOfFin rfl ⟨i, hi⟩) := by
  simp [substSubvars_def, xPoly_def, hi]

@[simp] lemma substSubvars_xPoly_of_ge {A : Finset ℕ} {i : ℕ} (hi : A.card ≤ i) :
    substSubvars R A (xPoly i) = 0 := by simp [substSubvars_def, xPoly_def, not_lt.mpr hi]

@[simp, grind =] lemma substSubvars_yPoly (A : Finset ℕ) (j : ℕ) :
    substSubvars R A (yPoly j) = yPoly j := by simp [substSubvars_def, yPoly_def]

/-- `substSubvars R A` acts as the identity on coefficients $q \in R[y]$. -/
lemma substSubvars_C (A : Finset ℕ) (q : MvPolynomial ℕ R) :
    substSubvars R A (MvPolynomial.C q) = MvPolynomial.C q := by simp [substSubvars_def]

private lemma orderEmbOfFin_range_apply (m : ℕ) (i : Fin (Finset.range m).card) :
    (Finset.range m).orderEmbOfFin rfl i = i.val :=
  congrFun ((Finset.orderEmbOfFin_unique (s := Finset.range m) rfl
    (fun x : Fin (Finset.range m).card ↦ Finset.mem_range.mpr (by simpa using x.isLt))
    Fin.val_strictMono).symm) i

/-- On any polynomial $P \in R[x; y]$ whose outer variables all have index $< m$, substituting the
initial segment `Finset.range m` acts as the identity. -/
theorem substSubvars_range_of_vars_lt {m : ℕ} {P : DoublePoly R} (hP : ∀ x ∈ P.vars, x < m) :
    substSubvars R (Finset.range m) P = P := by
  refine MvPolynomial.hom_congr_vars (f₁ := (substSubvars R (Finset.range m)).toRingHom)
    (f₂ := RingHom.id _) (RingHom.ext fun q ↦ substSubvars_C (Finset.range m) q)
    (fun i hi _ ↦ ?_) rfl
  have him : i < (Finset.range m).card := by simpa using hP i hi
  change substSubvars R (Finset.range m) (xPoly i) = xPoly i
  rw [substSubvars_xPoly_of_lt him, orderEmbOfFin_range_apply]

end DoublePolySemiring

section AdjNatDivDiff

variable {S : Type*} [CommRing S]

variable (S) in
/-- Adjacent divided-difference operator $\partial^{s_i} : S[x] \to S[x]$ exchanging variables
$x_i$ and $x_{i+1}$. -/
noncomputable def adjNatDivDiff (i : ℕ) : MvPolynomial ℕ S →ₗ[S] MvPolynomial ℕ S :=
  PaperLib.MvPolynomial.swapDividedDiff (Nat.ne_of_lt (Nat.lt_succ_self i))

variable (S) in
lemma adjNatDivDiff_def (i : ℕ) :
    adjNatDivDiff S i =
      PaperLib.MvPolynomial.swapDividedDiff (Nat.ne_of_lt (Nat.lt_succ_self i)) := rfl

/-- Defining relation $(x_i - x_{i+1}) \partial^{s_i}(f) = f - s_i(f)$. -/
@[simp, grind =] theorem mul_adjNatDivDiff (i : ℕ) (f : MvPolynomial ℕ S) :
    (MvPolynomial.X i - MvPolynomial.X (i + 1)) * adjNatDivDiff S i f =
      f - MvPolynomial.rename (Equiv.swap i (i + 1)) f := by
  rw [adjNatDivDiff_def, PaperLib.MvPolynomial.mul_swapDividedDiff]

/-- Uniqueness characterization of `Combinatorics.DoubleSchubert.adjNatDivDiff`. -/
theorem adjNatDivDiff_eq_iff (i : ℕ) {f g : MvPolynomial ℕ S} :
    adjNatDivDiff S i f = g ↔
      (MvPolynomial.X i - MvPolynomial.X (i + 1)) * g =
        f - MvPolynomial.rename (Equiv.swap i (i + 1)) f := by
  rw [adjNatDivDiff_def, PaperLib.MvPolynomial.swapDividedDiff_eq_iff]

@[simp] theorem adjNatDivDiff_eq_zero_iff (i : ℕ) {f : MvPolynomial ℕ S} :
    adjNatDivDiff S i f = 0 ↔ MvPolynomial.rename (Equiv.swap i (i + 1)) f = f := by
  rw [adjNatDivDiff_def, PaperLib.MvPolynomial.swapDividedDiff_eq_zero_iff]

@[simp] theorem adjNatDivDiff_C (i : ℕ) (c : S) : adjNatDivDiff S i (MvPolynomial.C c) = 0 := by
  rw [adjNatDivDiff_def, PaperLib.MvPolynomial.swapDividedDiff_C]

@[simp] theorem adjNatDivDiff_one (i : ℕ) : adjNatDivDiff S i (1 : MvPolynomial ℕ S) = 0 := by
  rw [adjNatDivDiff_def, PaperLib.MvPolynomial.swapDividedDiff_one]

@[simp] theorem adjNatDivDiff_X_self (i : ℕ) :
    adjNatDivDiff S i (MvPolynomial.X i : MvPolynomial ℕ S) = 1 := by
  rw [adjNatDivDiff_def, PaperLib.MvPolynomial.swapDividedDiff_X_left]

@[simp] theorem adjNatDivDiff_X_succ (i : ℕ) :
    adjNatDivDiff S i (MvPolynomial.X (i + 1) : MvPolynomial ℕ S) = -1 := by
  rw [adjNatDivDiff_def, PaperLib.MvPolynomial.swapDividedDiff_X_right]

/-- `adjNatDivDiff` vanishes on `X x` whenever `x ≠ i` and `x ≠ i + 1`. -/
theorem adjNatDivDiff_X_of_ne {i x : ℕ} (hxi : x ≠ i) (hx1 : x ≠ i + 1) :
    adjNatDivDiff S i (MvPolynomial.X x : MvPolynomial ℕ S) = 0 := by
  rw [adjNatDivDiff_def, PaperLib.MvPolynomial.swapDividedDiff_X_of_ne _ hxi hx1]

/-- Twisted Leibniz rule $\partial^{s_i}(f g) = \partial^{s_i}(f) g + s_i(f) \partial^{s_i}(g)$. -/
theorem adjNatDivDiff_mul (i : ℕ) (f g : MvPolynomial ℕ S) :
    adjNatDivDiff S i (f * g) =
      adjNatDivDiff S i f * g +
        MvPolynomial.rename (Equiv.swap i (i + 1)) f * adjNatDivDiff S i g := by
  rw [adjNatDivDiff_def, PaperLib.MvPolynomial.swapDividedDiff_mul]

/-- Symmetric twisted Leibniz rule
$\partial^{s_i}(f g) = f \partial^{s_i}(g) + \partial^{s_i}(f) s_i(g)$. -/
theorem adjNatDivDiff_mul_symm (i : ℕ) (f g : MvPolynomial ℕ S) :
    adjNatDivDiff S i (f * g) =
      f * adjNatDivDiff S i g +
        adjNatDivDiff S i f * MvPolynomial.rename (Equiv.swap i (i + 1)) g := by
  rw [adjNatDivDiff_def, PaperLib.MvPolynomial.swapDividedDiff_mul_symm]

/-- Swap-invariant linearity: if $s_i(f) = f$, then $\partial^{s_i}(f g) = f \partial^{s_i}(g)$. -/
theorem adjNatDivDiff_mul_of_swap_eq (i : ℕ) {f : MvPolynomial ℕ S}
    (hf : MvPolynomial.rename (Equiv.swap i (i + 1)) f = f) (g : MvPolynomial ℕ S) :
    adjNatDivDiff S i (f * g) = f * adjNatDivDiff S i g := by
  rw [adjNatDivDiff_def, PaperLib.MvPolynomial.swapDividedDiff_mul_of_rename_swap_eq _ hf]

/-- If neither `i` nor `i + 1` occurs in `f.vars`, then `adjNatDivDiff S i f = 0`. -/
theorem adjNatDivDiff_eq_zero_of_notMem_vars {i : ℕ} {f : MvPolynomial ℕ S}
    (hi : i ∉ f.vars) (hi1 : i + 1 ∉ f.vars) : adjNatDivDiff S i f = 0 := by
  rw [adjNatDivDiff_eq_zero_iff]
  refine MvPolynomial.hom_congr_vars
    (f₁ := (MvPolynomial.rename (Equiv.swap i (i + 1))).toRingHom) (f₂ := RingHom.id _)
    (RingHom.ext fun c ↦ by simp) (fun x hx _ ↦ ?_) rfl
  have hxi : x ≠ i := fun h ↦ hi (h ▸ hx)
  have hx1 : x ≠ i + 1 := fun h ↦ hi1 (h ▸ hx)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X, RingHom.id_apply,
    Equiv.swap_apply_of_ne_of_ne hxi hx1]

/-- Base change commutes with `adjNatDivDiff`. -/
theorem map_adjNatDivDiff {S₁ S₂ : Type*} [CommRing S₁] [CommRing S₂]
    (ψ : S₁ →+* S₂) (i : ℕ) (P : MvPolynomial ℕ S₁) :
    MvPolynomial.map ψ (adjNatDivDiff S₁ i P) = adjNatDivDiff S₂ i (MvPolynomial.map ψ P) := by
  symm; rw [adjNatDivDiff_eq_iff]
  simpa only [map_mul, map_sub, MvPolynomial.map_X, MvPolynomial.map_rename] using
    congrArg (MvPolynomial.map ψ) (mul_adjNatDivDiff (S := S₁) i P)

end AdjNatDivDiff

section PositivitySubsemirings

/-- The linear-difference positivity subsemiring $\mathcal{C}^+(x; y) \subseteq \mathbb{Z}[x; y]$
generated by $\{x_i - y_j \mid i, j \in \mathbb{N}\}$. -/
noncomputable def diffSubsemiring : Subsemiring (DoublePoly ℤ) :=
  Subsemiring.closure {P : DoublePoly ℤ | ∃ i j : ℕ, P = xPoly i - yPoly j}

lemma diffSubsemiring_def :
    diffSubsemiring =
      Subsemiring.closure {P : DoublePoly ℤ | ∃ i j : ℕ, P = xPoly i - yPoly j} := rfl

/-- Every linear difference $x_i - y_j$ belongs to `diffSubsemiring`. -/
theorem xPoly_sub_yPoly_mem_diffSubsemiring (i j : ℕ) :
    (xPoly i - yPoly j : DoublePoly ℤ) ∈ diffSubsemiring :=
  Subsemiring.subset_closure ⟨i, j, rfl⟩

/-- The Graham-nonnegative subsemiring $\mathcal{G}^+(y) \subseteq \mathbb{Z}[y]$ generated by the
simple root differences $\{y_{i+1} - y_i \mid i \in \mathbb{N}\}$. -/
noncomputable def grahamSubsemiring : Subsemiring (MvPolynomial ℕ ℤ) :=
  Subsemiring.closure
    {P : MvPolynomial ℕ ℤ | ∃ i : ℕ, P = MvPolynomial.X (i + 1) - MvPolynomial.X i}

lemma grahamSubsemiring_def :
    grahamSubsemiring =
      Subsemiring.closure
        {P : MvPolynomial ℕ ℤ | ∃ i : ℕ, P = MvPolynomial.X (i + 1) - MvPolynomial.X i} := rfl

/-- Every simple root difference $y_{i+1} - y_i$ belongs to `grahamSubsemiring`. -/
theorem X_succ_sub_X_mem_grahamSubsemiring (i : ℕ) :
    (MvPolynomial.X (i + 1) - MvPolynomial.X i : MvPolynomial ℕ ℤ) ∈ grahamSubsemiring :=
  Subsemiring.subset_closure ⟨i, rfl⟩

/-- Telescoping root difference: for $a \le b$, $y_b - y_a$ belongs to `grahamSubsemiring`. -/
theorem X_sub_X_mem_grahamSubsemiring {a b : ℕ} (h : a ≤ b) :
    (MvPolynomial.X b - MvPolynomial.X a : MvPolynomial ℕ ℤ) ∈ grahamSubsemiring := by
  induction b, h using Nat.le_induction with
  | base => rw [sub_self]; exact grahamSubsemiring.zero_mem
  | succ k _ ih =>
    rw [show (MvPolynomial.X (k + 1) - MvPolynomial.X a : MvPolynomial ℕ ℤ) =
      (MvPolynomial.X (k + 1) - MvPolynomial.X k) + (MvPolynomial.X k - MvPolynomial.X a) by ring]
    exact grahamSubsemiring.add_mem (X_succ_sub_X_mem_grahamSubsemiring k) ih

/-- Specializing $y_j \mapsto 0$ sends every element of `diffSubsemiring` to a polynomial in
$\mathbb{Z}[x]$ with nonnegative monomial coefficients. -/
theorem coeff_evalCoeffZero_nonneg_of_mem_diffSubsemiring {P : DoublePoly ℤ}
    (hP : P ∈ diffSubsemiring) (m : ℕ →₀ ℕ) : 0 ≤ (evalCoeffZero ℤ P).coeff m := by
  induction hP using Subsemiring.closure_induction generalizing m with
  | mem _ hQ =>
    obtain ⟨i, j, rfl⟩ := hQ
    rw [map_sub, evalCoeffZero_xPoly, evalCoeffZero_yPoly, sub_zero, MvPolynomial.coeff_X]
    split_ifs <;> omega
  | zero => simp
  | one => rw [map_one, MvPolynomial.coeff_one]; split_ifs <;> omega
  | add a b _ _ ha hb =>
    rw [map_add, AddMonoidAlgebra.coeff_add, add_apply]; exact add_nonneg (ha m) (hb m)
  | mul a b _ _ ha hb =>
    rw [map_mul, MvPolynomial.coeff_mul]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (ha x.1) (hb x.2)

/-- Permuting variables preserves monomial coefficient nonnegativity in $\mathbb{Z}[x]$. -/
theorem coeff_rename_nonneg {Q : MvPolynomial ℕ ℤ} (e : Equiv.Perm ℕ)
    (hQ : ∀ m, 0 ≤ Q.coeff m) (m : ℕ →₀ ℕ) : 0 ≤ (MvPolynomial.rename e Q).coeff m := by
  have hm : (m.mapDomain e.symm).mapDomain e = m := by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  rw [← hm, MvPolynomial.coeff_rename_mapDomain e e.injective]; exact hQ _

/-- Positive membership witness for `diffSubsemiring`: $x_0 - y_0 \in \mathcal{C}^+(x; y)$. -/
theorem xPoly_zero_sub_yPoly_zero_mem_diffSubsemiring :
    (xPoly 0 - yPoly 0 : DoublePoly ℤ) ∈ diffSubsemiring := xPoly_sub_yPoly_mem_diffSubsemiring 0 0

/-- Negative witness for `diffSubsemiring`: $y_0 - x_0 \notin \mathcal{C}^+(x; y)$. -/
theorem yPoly_zero_sub_xPoly_zero_notMem_diffSubsemiring :
    (yPoly 0 - xPoly 0 : DoublePoly ℤ) ∉ diffSubsemiring := by
  intro hmem
  let φ : DoublePoly ℤ →+* ℤ := (MvPolynomial.eval (fun _ : ℕ ↦ (1 : ℤ))).comp (evalCoeffZero ℤ)
  have hnonneg : ∀ P ∈ diffSubsemiring, 0 ≤ φ P := fun P hP ↦ by
    induction hP using Subsemiring.closure_induction with
    | mem _ hQ => obtain ⟨_, _, rfl⟩ := hQ; simp [φ]
    | zero | one => simp [φ]
    | add _ _ _ _ ha hb => rw [map_add]; exact add_nonneg ha hb
    | mul _ _ _ _ ha hb => rw [map_mul]; exact mul_nonneg ha hb
  have hval : φ (yPoly 0 - xPoly 0) = -1 := by simp [φ]
  have := hnonneg _ hmem; omega

/-- Positive membership witness for `grahamSubsemiring`: $y_2 - y_0 \in \mathcal{G}^+(y)$. -/
theorem X_two_sub_X_zero_mem_grahamSubsemiring :
    (MvPolynomial.X 2 - MvPolynomial.X 0 : MvPolynomial ℕ ℤ) ∈ grahamSubsemiring :=
  X_sub_X_mem_grahamSubsemiring (by omega)

/-- Negative witness for `grahamSubsemiring`: $y_0 - y_1 \notin \mathcal{G}^+(y)$. -/
theorem X_zero_sub_X_one_notMem_grahamSubsemiring :
    (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial ℕ ℤ) ∉ grahamSubsemiring := by
  intro hmem
  let ψ : MvPolynomial ℕ ℤ →+* ℤ := MvPolynomial.eval (fun k : ℕ ↦ (k : ℤ))
  have hnonneg : ∀ P ∈ grahamSubsemiring, 0 ≤ ψ P := fun P hP ↦ by
    induction hP using Subsemiring.closure_induction with
    | mem _ hQ => obtain ⟨_, rfl⟩ := hQ; simp [ψ]
    | zero | one => simp [ψ]
    | add _ _ _ _ ha hb => rw [map_add]; exact add_nonneg ha hb
    | mul _ _ _ _ ha hb => rw [map_mul]; exact mul_nonneg ha hb
  have hval : ψ (MvPolynomial.X 0 - MvPolynomial.X 1) = -1 := by simp [ψ]
  have := hnonneg _ hmem; omega

end PositivitySubsemirings

section EsymmPrefix

variable {R : Type*} [CommSemiring R]

variable (R) in
/-- The degree-$r$ elementary symmetric polynomial $e_{r, k}(x) = e_r(x_0, \dots, x_{k-1})$ embedded
into $R[x; y]$. -/
noncomputable def esymmPrefix (r k : ℕ) : DoublePoly R :=
  MvPolynomial.aeval (fun i : Fin k ↦ xPoly (R := R) i.val) (MvPolynomial.esymm (Fin k) R r)

variable (R) in
lemma esymmPrefix_def (r k : ℕ) :
    esymmPrefix R r k = MvPolynomial.aeval (fun i : Fin k ↦ xPoly (R := R) i.val)
      (MvPolynomial.esymm (Fin k) R r) := rfl

@[simp] theorem esymmPrefix_zero_left (k : ℕ) : esymmPrefix R 0 k = 1 := by simp [esymmPrefix_def]

/-- For $r > k$, the prefix elementary symmetric polynomial $e_{r, k}(x)$ vanishes. -/
theorem esymmPrefix_of_gt {r k : ℕ} (hrk : k < r) : esymmPrefix R r k = 0 := by
  rw [esymmPrefix_def, MvPolynomial.esymm,
    Finset.powersetCard_eq_empty.mpr (by simpa using hrk), Finset.sum_empty, map_zero]

/-- Pascal recurrence $e_{r+1, k+1}(x) = e_{r+1, k}(x) + x_k e_{r, k}(x)$. -/
theorem esymmPrefix_succ_succ (r k : ℕ) :
    esymmPrefix R (r + 1) (k + 1) = esymmPrefix R (r + 1) k + xPoly k * esymmPrefix R r k := by
  have huniv : (Finset.univ : Finset (Fin (k + 1))).val =
      Fin.last k ::ₘ (Finset.univ : Finset (Fin k)).val.map Fin.castSucc := by
    rw [Fin.univ_castSuccEmb, Finset.cons_val, Finset.map_val]; rfl
  rw [esymmPrefix_def, esymmPrefix_def, esymmPrefix_def,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.aeval_esymm_eq_multiset_esymm,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, huniv, Multiset.map_cons, Multiset.map_map,
    Fin.val_last, Multiset.esymm_cons]
  rfl

private lemma rename_aeval_doublePoly {τ : Type*} (e : ℕ ≃ ℕ) (g : τ → DoublePoly R)
    (p : MvPolynomial τ R) :
    MvPolynomial.rename e (MvPolynomial.aeval g p) =
      MvPolynomial.aeval (fun j ↦ MvPolynomial.rename e (g j)) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    exact MvPolynomial.rename_C e (algebraMap R (MvPolynomial ℕ R) c)
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, MvPolynomial.aeval_X, hp]

/-- For $i + 1 < k$, $e_{r, k}(x)$ is invariant under swapping $x_i$ and $x_{i+1}$. -/
theorem rename_swap_esymmPrefix_of_lt {i : ℕ} (r : ℕ) {k : ℕ} (hik : i + 1 < k) :
    MvPolynomial.rename (Equiv.swap i (i + 1)) (esymmPrefix R r k) = esymmPrefix R r k := by
  let σ : Equiv.Perm (Fin k) := Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hik⟩
  have hσ : ∀ j : Fin k, Equiv.swap i (i + 1) j.val = (σ j).val := fun j ↦ by
    simp only [σ, Equiv.swap_apply_def, Fin.ext_iff]; split_ifs <;> simp_all
  rw [esymmPrefix_def, rename_aeval_doublePoly]; simp only [rename_xPoly, hσ]
  have hcomp : (fun j : Fin k ↦ xPoly (R := R) (σ j).val) =
      (fun j : Fin k ↦ xPoly (R := R) j.val) ∘ σ := rfl
  rw [hcomp, ← MvPolynomial.aeval_rename, MvPolynomial.esymm_isSymmetric (Fin k) R r σ]

/-- Every outer variable occurring in `esymmPrefix R r k` has index strictly less than `k`. -/
theorem lt_of_mem_vars_esymmPrefix {r k x : ℕ} (hx : x ∈ (esymmPrefix R r k).vars) : x < k := by
  rw [esymmPrefix_def, MvPolynomial.esymm, map_sum] at hx
  obtain ⟨t, -, hxt⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hx)
  rw [map_prod] at hxt
  obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_prod _ hxt)
  rw [MvPolynomial.aeval_X] at hxi; exact (mem_vars_xPoly hxi) ▸ i.isLt

end EsymmPrefix

section CauchyMolevSagan

variable {R : Type*} [CommRing R]

variable (R) in
/-- The degree-$d$ complete homogeneous symmetric polynomial evaluated at negated inner variables,
$h_{d, m}(-y) = h_d(-y_0, \dots, -y_{m-1}) \in R[x; y]$. -/
noncomputable def hsymmNegPrefix (d m : ℕ) : DoublePoly R :=
  MvPolynomial.C (MvPolynomial.aeval (fun j : Fin m ↦ -(MvPolynomial.X j.val : MvPolynomial ℕ R))
    (MvPolynomial.hsymm (Fin m) R d))

variable (R) in
lemma hsymmNegPrefix_def (d m : ℕ) :
    hsymmNegPrefix R d m = MvPolynomial.C (MvPolynomial.aeval
      (fun j : Fin m ↦ -(MvPolynomial.X j.val : MvPolynomial ℕ R))
      (MvPolynomial.hsymm (Fin m) R d)) := rfl

@[simp] theorem hsymmNegPrefix_zero_left (m : ℕ) : hsymmNegPrefix R 0 m = 1 := by
  simp [hsymmNegPrefix_def]

@[simp] theorem hsymmNegPrefix_zero_right {d : ℕ} (hd : 1 ≤ d) : hsymmNegPrefix R d 0 = 0 := by
  have hempty : IsEmpty (Sym (Fin 0) d) := ⟨fun s ↦ by
    obtain ⟨x, -⟩ :=
        Multiset.card_pos_iff_exists_mem.mp (by rw [s.property]; omega); exact Fin.elim0 x⟩
  simp [hsymmNegPrefix_def, MvPolynomial.hsymm]

@[simp] lemma vars_hsymmNegPrefix (d m : ℕ) : (hsymmNegPrefix R d m).vars = ∅ := MvPolynomial.vars_C

@[simp] lemma rename_hsymmNegPrefix (e : ℕ ≃ ℕ) (d m : ℕ) :
    MvPolynomial.rename e (hsymmNegPrefix R d m) = hsymmNegPrefix R d m := MvPolynomial.rename_C e _

private lemma hsymmNegPrefix_one_right (d : ℕ) :
    hsymmNegPrefix R d 1 = (-(yPoly 0 : DoublePoly R)) ^ d := by
  have hps := congrArg (PowerSeries.coeff d) (TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := R)
    (fun j : Fin 1 ↦ -(MvPolynomial.X j.val : MvPolynomial ℕ R)))
  rw [Fin.prod_univ_one, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Fin.val_zero] at hps
  rw [hsymmNegPrefix_def, hps, yPoly_def, ← map_neg, ← map_pow]

/-- Pascal recurrence $h_{d+1, m+1}(-y) = h_{d+1, m}(-y) - y_m h_{d, m+1}(-y)$. -/
theorem hsymmNegPrefix_succ_succ (d m : ℕ) :
    hsymmNegPrefix R (d + 1) (m + 1) =
      hsymmNegPrefix R (d + 1) m - yPoly m * hsymmNegPrefix R d (m + 1) := by
  let hRaw (n k : ℕ) : MvPolynomial ℕ R :=
    MvPolynomial.aeval (fun j : Fin k ↦ -(MvPolynomial.X j.val : MvPolynomial ℕ R))
      (MvPolynomial.hsymm (Fin k) R n)
  let a : MvPolynomial ℕ R := -(MvPolynomial.X m : MvPolynomial ℕ R)
  have hprod : PowerSeries.mk (fun n ↦ hRaw n (m + 1)) =
      PowerSeries.mk (fun n ↦ hRaw n m) * PowerSeries.mk (fun n ↦ a ^ n) := by
    simp only [hRaw, TauCeti.mk_aeval_hsymm_eq_prod_mk_pow, Fin.prod_univ_castSucc,
      Fin.val_castSucc, Fin.val_last, a]
  have hinv : PowerSeries.mk (fun n ↦ hRaw n (m + 1)) *
      (1 - PowerSeries.C a * PowerSeries.X) = PowerSeries.mk (fun n ↦ hRaw n m) := by
    rw [hprod, mul_assoc, TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one, mul_one]
  have hcoeff := congrArg (PowerSeries.coeff (d + 1)) hinv
  rw [mul_sub, mul_one, ← mul_assoc, map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at hcoeff
  have hrel : hRaw (d + 1) (m + 1) = hRaw (d + 1) m - MvPolynomial.X m * hRaw d (m + 1) := by
    dsimp only [a] at hcoeff; linear_combination hcoeff
  simp only [hsymmNegPrefix_def, yPoly_def, ← map_mul, ← map_sub]
  exact congrArg MvPolynomial.C hrel

variable (R) in
/-- Single-column linear factorial elementary polynomial
$E_k(x; y_j) = \prod_{i=0}^{k-1} (x_i - y_j) \in R[x; y]$. -/
noncomputable def linearFactElem (k j : ℕ) : DoublePoly R :=
  ∏ i ∈ Finset.range k, (xPoly i - yPoly j)

variable (R) in
lemma linearFactElem_def (k j : ℕ) :
    linearFactElem R k j = ∏ i ∈ Finset.range k, (xPoly i - yPoly j) := rfl

@[simp] theorem linearFactElem_zero (j : ℕ) : linearFactElem R 0 j = 1 := Finset.prod_range_zero _

/-- Step product formula $E_{k+1}(x; y_j) = E_k(x; y_j) (x_k - y_j)$. -/
theorem linearFactElem_succ (k j : ℕ) :
    linearFactElem R (k + 1) j = linearFactElem R k j * (xPoly k - yPoly j) :=
  Finset.prod_range_succ _ k

variable (R) in
/-- Elementary-symmetric expansion
$E_k(x; y_j) = \sum_{r=0}^k e_{r, k}(x) (-y_j)^{k - r}$. -/
theorem linearFactElem_eq_sum_esymmPrefix (k j : ℕ) :
    linearFactElem R k j =
      ∑ r ∈ Finset.range (k + 1), esymmPrefix R r k * (-(yPoly j : DoublePoly R)) ^ (k - r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    set y : DoublePoly R := -(yPoly j : DoublePoly R)
    rw [linearFactElem_succ, ih, Finset.sum_range_succ' _ (k + 1)]
    simp only [Nat.add_sub_add_right, esymmPrefix_zero_left, one_mul, Nat.sub_zero,
      esymmPrefix_succ_succ]
    have h1 : ∑ r ∈ Finset.range (k + 1),
        (esymmPrefix R (r + 1) k + xPoly k * esymmPrefix R r k) * y ^ (k - r) =
        (∑ r ∈ Finset.range (k + 1), esymmPrefix R (r + 1) k * y ^ (k - r)) +
          (∑ r ∈ Finset.range (k + 1), esymmPrefix R r k * y ^ (k - r)) * xPoly k := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    have h2 : (∑ r ∈ Finset.range (k + 1), esymmPrefix R (r + 1) k * y ^ (k - r)) + y ^ (k + 1) =
        (∑ r ∈ Finset.range (k + 1), esymmPrefix R r k * y ^ (k - r)) * y := by
      rw [Finset.sum_range_succ _ k, esymmPrefix_of_gt (Nat.lt_succ_self k), zero_mul, add_zero,
        Finset.sum_mul, Finset.sum_range_succ']
      simp only [esymmPrefix_zero_left, one_mul, Nat.sub_zero, ← pow_succ]
      refine congrArg (· + y ^ (k + 1)) (Finset.sum_congr rfl fun r hr ↦ ?_)
      rw [show k - r = k - (r + 1) + 1 by have := Finset.mem_range.mp hr; omega, pow_succ,
        mul_assoc]
    rw [h1, add_assoc, add_comm (_ * xPoly k), ← add_assoc, h2]; dsimp only [y]; ring

variable (R) in
/-- The Cauchy convolution sum
$C_{p, k}(x; y) = \sum_{r=0}^p e_{r, k}(x) h_{p - r, k + 1 - p}(-y)$ for $p \le k$ (and $0$ for
$p > k$). -/
noncomputable def cauchyElemSum (p k : ℕ) : DoublePoly R :=
  if p ≤ k then
    ∑ r ∈ Finset.range (p + 1), esymmPrefix R r k * hsymmNegPrefix R (p - r) (k + 1 - p)
  else 0

variable (R) in
lemma cauchyElemSum_def (p k : ℕ) :
    cauchyElemSum R p k = if p ≤ k then
      ∑ r ∈ Finset.range (p + 1), esymmPrefix R r k * hsymmNegPrefix R (p - r) (k + 1 - p)
    else 0 := rfl

@[simp] theorem cauchyElemSum_zero_left (k : ℕ) : cauchyElemSum R 0 k = 1 := by
  simp [cauchyElemSum_def]

/-- For $p > k$, `cauchyElemSum R p k` vanishes. -/
theorem cauchyElemSum_of_gt {p k : ℕ} (hpk : k < p) : cauchyElemSum R p k = 0 := by
  rw [cauchyElemSum_def, ite_eq_right (not_le.mpr hpk)]

/-- At $p = k$, $C_{k, k}(x; y) = E_k(x; y_0)$. -/
theorem cauchyElemSum_self (k : ℕ) : cauchyElemSum R k k = linearFactElem R k 0 := by
  rw [cauchyElemSum_def, ite_eq_left le_rfl, show k + 1 - k = 1 by omega,
    linearFactElem_eq_sum_esymmPrefix]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [hsymmNegPrefix_one_right]

/-- Pascal recurrence for `cauchyElemSum`: for $1 \le p < k$,
$C_{p, k}(x; y) = C_{p, k - 1}(x; y) + (x_{k - 1} - y_{k - p}) C_{p - 1, k - 1}(x; y)$. -/
theorem cauchyElemSum_succ_of_lt {p k : ℕ} (hp : 1 ≤ p) (hpk : p < k) :
    cauchyElemSum R p k =
      cauchyElemSum R p (k - 1) +
        (xPoly (k - 1) - yPoly (k - p)) * cauchyElemSum R (p - 1) (k - 1) := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set m : ℕ := k' - p'
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, show k' + 1 - (p' + 1) = m by omega,
    cauchyElemSum_def, ite_eq_left (by omega), show k' + 1 + 1 - (p' + 1) = m + 1 by omega,
    cauchyElemSum_def, ite_eq_left (by omega), show k' + 1 - (p' + 1) = m by omega,
    cauchyElemSum_def, ite_eq_left (by omega), show k' + 1 - p' = m + 1 by omega]
  set S_prev : DoublePoly R :=
    ∑ r ∈ Finset.range (p' + 1), esymmPrefix R r k' * hsymmNegPrefix R (p' - r) (m + 1)
  have hstep1 : ∑ r ∈ Finset.range (p' + 2),
      esymmPrefix R r (k' + 1) * hsymmNegPrefix R (p' + 1 - r) (m + 1) =
      (∑ r ∈ Finset.range (p' + 2),
        esymmPrefix R r k' * hsymmNegPrefix R (p' + 1 - r) (m + 1)) + xPoly k' * S_prev := by
    rw [Finset.sum_range_succ' _ (p' + 1), Finset.sum_range_succ' _ (p' + 1)]
    simp only [esymmPrefix_zero_left, one_mul, Nat.sub_zero, Nat.add_sub_add_right,
      esymmPrefix_succ_succ, S_prev, Finset.mul_sum]
    have hsplit : ∑ s ∈ Finset.range (p' + 1),
        (esymmPrefix R (s + 1) k' + xPoly k' * esymmPrefix R s k') *
          hsymmNegPrefix R (p' - s) (m + 1) =
        (∑ s ∈ Finset.range (p' + 1),
          esymmPrefix R (s + 1) k' * hsymmNegPrefix R (p' - s) (m + 1)) +
          ∑ s ∈ Finset.range (p' + 1),
            xPoly k' * (esymmPrefix R s k' * hsymmNegPrefix R (p' - s) (m + 1)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hsplit]; ring
  have hstep2 : ∑ r ∈ Finset.range (p' + 2),
      esymmPrefix R r k' * hsymmNegPrefix R (p' + 1 - r) (m + 1) =
      (∑ r ∈ Finset.range (p' + 2), esymmPrefix R r k' * hsymmNegPrefix R (p' + 1 - r) m) -
        yPoly m * S_prev := by
    rw [Finset.sum_range_succ _ (p' + 1), Finset.sum_range_succ _ (p' + 1)]
    simp only [Nat.sub_self, hsymmNegPrefix_zero_left, mul_one, S_prev, Finset.mul_sum]
    have hrec : ∑ r ∈ Finset.range (p' + 1),
        esymmPrefix R r k' * hsymmNegPrefix R (p' + 1 - r) (m + 1) =
        (∑ r ∈ Finset.range (p' + 1), esymmPrefix R r k' * hsymmNegPrefix R (p' + 1 - r) m) -
          ∑ r ∈ Finset.range (p' + 1),
            yPoly m * (esymmPrefix R r k' * hsymmNegPrefix R (p' - r) (m + 1)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [show p' + 1 - r = p' - r + 1 by have := Finset.mem_range.mp hr; omega,
        hsymmNegPrefix_succ_succ]; ring
    rw [hrec]; ring
  rw [hstep1, hstep2]; ring

variable (R) in
/-- The Molev–Sagan column sum
$M_{p, k}(x; y) = \sum_{a} \prod_{r=0}^{p-1} (x_{a(r) + r} - y_{a(r)})$ over monotone maps
$a : \mathrm{Fin}\, p \to \mathrm{Fin}(k - p + 1)$ when $p \le k$ (and $0$ when $p > k$). -/
noncomputable def molevSaganElemSum (p k : ℕ) : DoublePoly R :=
  if p ≤ k then
    ∑ a ∈ (Finset.univ : Finset (Fin p → Fin (k - p + 1))).filter Monotone,
      ∏ r : Fin p, (xPoly ((a r).val + r.val) - yPoly (a r).val)
  else 0

variable (R) in
lemma molevSaganElemSum_def (p k : ℕ) :
    molevSaganElemSum R p k = if p ≤ k then
      ∑ a ∈ (Finset.univ : Finset (Fin p → Fin (k - p + 1))).filter Monotone,
        ∏ r : Fin p, (xPoly ((a r).val + r.val) - yPoly (a r).val)
    else 0 := rfl

variable (R) in
private noncomputable def msRaw (p m : ℕ) : DoublePoly R :=
  ∑ a ∈ (Finset.univ : Finset (Fin p → Fin m)).filter Monotone,
    ∏ r : Fin p, (xPoly ((a r).val + r.val) - yPoly (a r).val)

private lemma molevSaganElemSum_eq_msRaw {p k : ℕ} (hpk : p ≤ k) :
    molevSaganElemSum R p k = msRaw R p (k - p + 1) := by
  rw [molevSaganElemSum_def, ite_eq_left hpk, msRaw]

@[simp] theorem molevSaganElemSum_zero_left (k : ℕ) : molevSaganElemSum R 0 k = 1 := by
  rw [molevSaganElemSum_eq_msRaw (Nat.zero_le k), msRaw]
  have hfilt : ((Finset.univ : Finset (Fin 0 → Fin (k - 0 + 1))).filter Monotone) =
      {Fin.elim0} := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ ↦ funext fun x ↦ x.elim0, fun _ x ↦ x.elim0⟩
  rw [hfilt, Finset.sum_singleton, Fintype.prod_empty]

/-- For $p > k$, `molevSaganElemSum R p k` vanishes. -/
theorem molevSaganElemSum_of_gt {p k : ℕ} (hpk : k < p) : molevSaganElemSum R p k = 0 := by
  rw [molevSaganElemSum_def, ite_eq_right (not_le.mpr hpk)]

/-- At $p = k$, $M_{k, k}(x; y) = E_k(x; y_0)$. -/
theorem molevSaganElemSum_self (k : ℕ) : molevSaganElemSum R k k = linearFactElem R k 0 := by
  rw [molevSaganElemSum_eq_msRaw le_rfl, Nat.sub_self, zero_add, msRaw]
  have hfilt : ((Finset.univ : Finset (Fin k → Fin 1)).filter Monotone) = {fun _ ↦ 0} := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ ↦ funext fun i ↦ Subsingleton.elim (a i) 0,
      fun _ _ _ _ ↦ le_of_eq (Subsingleton.elim _ _)⟩
  rw [hfilt, Finset.sum_singleton, linearFactElem_def, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun r _ ↦ by simp

private lemma msRaw_succ_succ (p c : ℕ) :
    msRaw R (p + 1) (c + 2) =
      msRaw R (p + 1) (c + 1) + (xPoly (c + 1 + p) - yPoly (c + 1)) * msRaw R p (c + 2) := by
  let S := (Finset.univ : Finset (Fin (p + 1) → Fin (c + 2))).filter Monotone
  let term (a : Fin (p + 1) → Fin (c + 2)) : DoublePoly R :=
    ∏ r : Fin (p + 1), (xPoly ((a r).val + r.val) - yPoly (a r).val)
  change ∑ a ∈ S, term a = _
  rw [← Finset.sum_filter_add_sum_filter_not S (fun a ↦ a (Fin.last p) = Fin.last (c + 1)) term,
    add_comm]
  congr 1
  · refine (Finset.sum_nbij (fun a₁ : Fin (p + 1) → Fin (c + 1) ↦ Fin.castSucc ∘ a₁)
      ?_ ?_ ?_ ?_).symm
    · intro a₁ ha₁
      have hmono : Monotone a₁ := (Finset.mem_filter.mp ha₁).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun _ _ h ↦ Fin.castSucc_le_castSucc_iff.mpr (hmono h)⟩, fun heq ↦ ?_⟩
      have := congrArg Fin.val heq
      simp only [Function.comp_apply, Fin.val_castSucc, Fin.val_last] at this
      exact absurd this (Nat.ne_of_lt (a₁ (Fin.last p)).isLt)
    · intro a₁ _ b₁ _ hab; exact funext fun r ↦ Fin.castSucc_injective _ (congrFun hab r)
    · intro a ha
      obtain ⟨haS, hne⟩ := Finset.mem_filter.mp ha
      have hmono : Monotone a := (Finset.mem_filter.mp haS).2
      have hlt_last : (a (Fin.last p)).val < c + 1 := by
        have h1 := (a (Fin.last p)).isLt
        have h2 : (a (Fin.last p)).val ≠ c + 1 := fun h ↦ hne (Fin.ext h); omega
      have hlt : ∀ r : Fin (p + 1), (a r).val < c + 1 := fun r ↦
        lt_of_le_of_lt (hmono (Fin.le_last r)) hlt_last
      refine ⟨fun r ↦ ⟨(a r).val, hlt r⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij ↦ hmono hij⟩,
        funext fun r ↦ Fin.ext rfl⟩
    · intro a₁ _; exact Finset.prod_congr rfl fun r _ ↦ rfl
  · rw [msRaw, Finset.mul_sum]
    refine (Finset.sum_nbij (fun a₂ : Fin p → Fin (c + 2) ↦ Fin.snoc a₂ (Fin.last (c + 1)))
      ?_ ?_ ?_ ?_).symm
    · intro a₂ ha₂
      have hmono : Monotone a₂ := (Finset.mem_filter.mp ha₂).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Fin.snoc_last _ _⟩
      intro i j
      refine Fin.lastCases (fun _ ↦ by rw [Fin.snoc_last]; exact Fin.le_last _) (fun j' ↦ ?_) j
      refine Fin.lastCases (fun hij ↦ absurd hij (not_le.mpr (Fin.castSucc_lt_last j')))
        (fun i' hij ↦ ?_) i
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hmono (Fin.castSucc_le_castSucc_iff.mp hij)
    · intro a₂ _ b₂ _ hab
      exact funext fun r ↦ by simpa only [Fin.snoc_castSucc] using congrFun hab r.castSucc
    · intro a ha
      obtain ⟨haS, hlast⟩ := Finset.mem_filter.mp ha
      have hmono : Monotone a := (Finset.mem_filter.mp haS).2
      refine ⟨a ∘ Fin.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun _ _ h ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr h)⟩, funext fun r ↦ ?_⟩
      dsimp only
      exact Fin.lastCases (by rw [Fin.snoc_last, hlast]) (fun r' ↦ by rw [Fin.snoc_castSucc]; rfl) r
    · intro a₂ _; dsimp only [term]; rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]; ring

/-- Pascal recurrence for `molevSaganElemSum`: for $1 \le p < k$,
$M_{p, k}(x; y) = M_{p, k - 1}(x; y) + (x_{k - 1} - y_{k - p}) M_{p - 1, k - 1}(x; y)$. -/
theorem molevSaganElemSum_succ_of_lt {p k : ℕ} (hp : 1 ≤ p) (hpk : p < k) :
    molevSaganElemSum R p k =
      molevSaganElemSum R p (k - 1) +
        (xPoly (k - 1) - yPoly (k - p)) * molevSaganElemSum R (p - 1) (k - 1) := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  set c : ℕ := k - (p' + 2)
  rw [molevSaganElemSum_eq_msRaw (by omega), molevSaganElemSum_eq_msRaw (by omega),
    molevSaganElemSum_eq_msRaw (by omega), show k - (p' + 1) + 1 = c + 2 by omega,
    show k - 1 - (p' + 1) + 1 = c + 1 by omega, Nat.add_sub_cancel,
    show k - 1 - p' + 1 = c + 2 by omega, show k - 1 = c + 1 + p' by omega,
    show k - (p' + 1) = c + 1 by omega, msRaw_succ_succ]

variable (R) in
/-- **Cauchy–Molev–Sagan identity**: the Cauchy convolution sum `cauchyElemSum` equals the
Molev–Sagan monotone column sum `molevSaganElemSum` for all $p, k \in \mathbb{N}$. -/
theorem cauchyElemSum_eq_molevSaganElemSum (p k : ℕ) :
    cauchyElemSum R p k = molevSaganElemSum R p k := by
  induction k generalizing p with
  | zero =>
    rcases eq_or_ne p 0 with rfl | hp
    · rw [cauchyElemSum_zero_left, molevSaganElemSum_zero_left]
    · rw [cauchyElemSum_of_gt (by omega), molevSaganElemSum_of_gt (by omega)]
  | succ k ih =>
    rcases lt_or_ge (k + 1) p with hgt | hle
    · rw [cauchyElemSum_of_gt hgt, molevSaganElemSum_of_gt hgt]
    · rcases eq_or_ne p 0 with rfl | hp0
      · rw [cauchyElemSum_zero_left, molevSaganElemSum_zero_left]
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · rw [cauchyElemSum_self, molevSaganElemSum_self]
        · rw [cauchyElemSum_succ_of_lt (by omega) hlt,
            molevSaganElemSum_succ_of_lt (by omega) hlt, Nat.add_sub_cancel, ih, ih]

/-- Explicit nontrivial instance $C_{1, 2}(x; y) = (x_0 - y_0) + (x_1 - y_1)$. -/
theorem cauchyElemSum_one_two :
    cauchyElemSum R 1 2 = (xPoly 0 - yPoly 0) + (xPoly 1 - yPoly 1) := by
  rw [cauchyElemSum_succ_of_lt le_rfl (by omega)]; simp [cauchyElemSum_self, linearFactElem_succ]

variable (R) in
/-- Diagonal vanishing: for $p \le k$, specializing $x_i \mapsto y_i$ sends $C_{p, k}(x; y)$ to
$1$ if $p = 0$ and $0$ if $p \ge 1$. -/
theorem evalDiag_cauchyElemSum {p k : ℕ} (hpk : p ≤ k) :
    evalDiag R (cauchyElemSum R p k) = if p = 0 then 1 else 0 := by
  rw [cauchyElemSum_eq_molevSaganElemSum]
  rcases p with _ | p'
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte, molevSaganElemSum_def, ite_eq_left hpk,
      map_sum, map_prod]
    exact Finset.sum_eq_zero fun a _ ↦
      Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (p' + 1))) (by simp)

private lemma lt_of_mem_vars_cauchyElemSum {q m x : ℕ}
    (hx : x ∈ (cauchyElemSum R q m).vars) : x < m := by
  rw [cauchyElemSum_def] at hx; split_ifs at hx with hqm
  · obtain ⟨r, -, hxr⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hx)
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hxr) with hxe | hxh
    · exact lt_of_mem_vars_esymmPrefix hxe
    · rw [vars_hsymmNegPrefix] at hxh; exact False.elim (Finset.notMem_empty x hxh)
  · rw [MvPolynomial.vars_0] at hx; exact False.elim (Finset.notMem_empty x hx)

private lemma rename_swap_cauchyElemSum_of_lt {i q m : ℕ} (him : i + 1 < m) :
    MvPolynomial.rename (Equiv.swap i (i + 1)) (cauchyElemSum R q m) = cauchyElemSum R q m := by
  rw [cauchyElemSum_def]; split_ifs with hqm
  · rw [map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, rename_swap_esymmPrefix_of_lt r him, rename_hsymmNegPrefix]
  · exact map_zero _

private lemma adjNatDivDiff_cauchyElemSum_eq_zero_of_ge {i q m : ℕ} (hmi : m ≤ i) :
    adjNatDivDiff (MvPolynomial ℕ R) i (cauchyElemSum R q m) = 0 :=
  adjNatDivDiff_eq_zero_of_notMem_vars
    (fun h ↦ by have := lt_of_mem_vars_cauchyElemSum h; omega)
    (fun h ↦ by have := lt_of_mem_vars_cauchyElemSum h; omega)

variable (R) in
/-- Adjacent divided-difference action on `cauchyElemSum`: for $1 \le p \le k$,
$\partial^{s_i}(C_{p, k}(x; y))$ equals $C_{p - 1, k - 1}(x; y)$ if $i = k - 1$ and $0$
otherwise. -/
theorem adjNatDivDiff_cauchyElemSum {p k : ℕ} (hp : 1 ≤ p) (hpk : p ≤ k) (i : ℕ) :
    adjNatDivDiff (MvPolynomial ℕ R) i (cauchyElemSum R p k) =
      if i = k - 1 then cauchyElemSum R (p - 1) (k - 1) else 0 := by
  rcases lt_trichotomy i (k - 1) with hilt | rfl | higt
  · rw [ite_eq_right (Nat.ne_of_lt hilt), adjNatDivDiff_eq_zero_iff]
    exact rename_swap_cauchyElemSum_of_lt (by omega)
  · rw [ite_eq_left rfl]
    have hx_diff : ∀ j : ℕ, adjNatDivDiff (MvPolynomial ℕ R) (k - 1)
        (xPoly (k - 1) - yPoly j : DoublePoly R) = 1 := fun j ↦ by
      rw [map_sub, xPoly_def, yPoly_def, adjNatDivDiff_X_self, adjNatDivDiff_C, sub_zero]
    have hswap_prev : MvPolynomial.rename (Equiv.swap (k - 1) (k - 1 + 1))
        (cauchyElemSum R (p - 1) (k - 1)) = cauchyElemSum R (p - 1) (k - 1) :=
      (adjNatDivDiff_eq_zero_iff (k - 1)).mp (adjNatDivDiff_cauchyElemSum_eq_zero_of_ge le_rfl)
    rcases eq_or_lt_of_le hpk with rfl | hplt
    · obtain ⟨k', rfl⟩ : ∃ k', p = k' + 1 := ⟨p - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hx_diff hswap_prev ⊢
      rw [cauchyElemSum_self, linearFactElem_succ, ← cauchyElemSum_self,
        adjNatDivDiff_mul_of_swap_eq k' hswap_prev, hx_diff 0, mul_one]
    · rw [cauchyElemSum_succ_of_lt hp hplt, map_add,
        adjNatDivDiff_cauchyElemSum_eq_zero_of_ge le_rfl, zero_add, mul_comm,
        adjNatDivDiff_mul_of_swap_eq (k - 1) hswap_prev, hx_diff (k - p), mul_one]
  · rw [ite_eq_right (Nat.ne_of_gt higt)]
    exact adjNatDivDiff_cauchyElemSum_eq_zero_of_ge (by omega)

end CauchyMolevSagan

/-- Substituting any subset $A \subseteq \mathbb{N}$ of cardinality $|A| \ge k$ into
`molevSaganElemSum ℤ p k` yields an element of `diffSubsemiring`. -/
theorem substSubvars_molevSaganElemSum_mem_diffSubsemiring {p k : ℕ} (A : Finset ℕ)
    (hA : k ≤ A.card) :
    substSubvars ℤ A (molevSaganElemSum ℤ p k) ∈ diffSubsemiring := by
  rw [molevSaganElemSum_def]; split_ifs with hpk
  · rw [map_sum]; refine diffSubsemiring.sum_mem fun a _ ↦ ?_
    rw [map_prod]; refine diffSubsemiring.prod_mem fun r _ ↦ ?_
    have hlt : (a r).val + r.val < A.card := by have := (a r).isLt; have := r.isLt; omega
    rw [map_sub, substSubvars_xPoly_of_lt hlt, substSubvars_yPoly]
    exact xPoly_sub_yPoly_mem_diffSubsemiring _ _
  · rw [map_zero]; exact diffSubsemiring.zero_mem

private lemma val_le_of_strictMono {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) (i : Fin n) :
    i.val ≤ f i := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    exact Nat.succ_le_of_lt
      ((ih (Nat.lt_of_succ_lt hm)).trans_lt (hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))))

/-- Specializing $x_r \mapsto y_{b_r}$ via `substSubvars ℤ A` followed by `evalDiag ℤ` sends
`molevSaganElemSum ℤ p k` into the Graham-nonnegative subsemiring `grahamSubsemiring` whenever
$|A| \ge k$. -/
theorem evalDiag_substSubvars_molevSaganElemSum_mem_grahamSubsemiring {p k : ℕ} (A : Finset ℕ)
    (hA : k ≤ A.card) :
    evalDiag ℤ (substSubvars ℤ A (molevSaganElemSum ℤ p k)) ∈ grahamSubsemiring := by
  rw [molevSaganElemSum_def]; split_ifs with hpk
  · simp only [map_sum, map_prod]
    refine grahamSubsemiring.sum_mem fun a _ ↦ grahamSubsemiring.prod_mem fun r _ ↦ ?_
    have hlt : (a r).val + r.val < A.card := by have := (a r).isLt; have := r.isLt; omega
    rw [map_sub, map_sub, substSubvars_xPoly_of_lt hlt, substSubvars_yPoly,
      evalDiag_xPoly, evalDiag_yPoly]
    have hle : (a r).val ≤ A.orderEmbOfFin rfl ⟨(a r).val + r.val, hlt⟩ :=
      (Nat.le_add_right _ _).trans
        (val_le_of_strictMono (A.orderEmbOfFin rfl).strictMono ⟨(a r).val + r.val, hlt⟩)
    exact X_sub_X_mem_grahamSubsemiring hle
  · simp only [map_zero]; exact grahamSubsemiring.zero_mem

end Combinatorics.DoubleSchubert
