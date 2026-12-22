module

public import PaperLib.Probability.RandomMatrixUniversality.GaussianResolvent
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Combinatorics.Enumerative.Catalan.Basic
import TauCeti.Combinatorics.Enumerative.PerfectMatching
import TauCeti.LinearAlgebra.Matrix.Trace.Pow
import TauCeti.Probability.RandomMatrix.SpectralMoment.Extremes

/-!
# Macroscopic Operator-Norm Bounds for Generalized Gaussian Profile Matrices

Under standard Lean axioms, macroscopic operator-norm bounds for generalized Wigner Gaussian
profile matrices
`gaussianProfileMatrix a`:

1. Uniform-in-vertex Catalan + crossing-rewiring recursion on single-cycle permutations.
2. Even-moment trace bound `integral_re_trace_pow_two_mul_gaussianProfileMatrix_le`.
3. Superpolynomial macroscopic operator-norm tail bound
   `measure_opNorm_gt_le_inv_pow_gaussianProfileMatrix` and convergence in probability
   `tendsto_measure_opNorm_gt_gaussianProfileMatrix`.
-/

public section

noncomputable section

open Complex Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal Matrix.Norms.L2Operator NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Cycle cutting, Catalan + crossing recursion, and operator-norm tail bound -/

section MacroscopicOpNorm

private def walkValid {N : ℕ} {α : Type} (σ π : Equiv.Perm α)
    (pin : Option (α × Fin N)) (w : α → Fin N) : Prop :=
  (∀ t : α, w t = w (σ (π t))) ∧ match pin with | none => True | some (x₀, i) => w x₀ = i

private instance decWalkValid {N : ℕ} {α : Type} [Fintype α]
    (σ π : Equiv.Perm α) (pin : Option (α × Fin N)) (w : α → Fin N) :
    Decidable (walkValid σ π pin w) := by
  unfold walkValid
  cases pin with
  | none => exact instDecidableAnd
  | some p => exact instDecidableAnd

private def rootedWalkWeight {N : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (a : Fin N → Fin N → ℝ) (σ : Equiv.Perm α) (pin : Option (α × Fin N))
    (π : Equiv.Perm α) : ℝ :=
  ∑ w : α → Fin N, if walkValid σ π pin w then ∏ t : α, Real.sqrt (a (w t) (w (σ t))) else 0

private def rootedMomentSum {N : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (a : Fin N → Fin N → ℝ) (σ : Equiv.Perm α) (pin : Option (α × Fin N)) : ℝ :=
  ∑ π ∈ pairingPerms (Finset.univ : Finset α), rootedWalkWeight a σ pin π

private lemma rootedWalkWeight_nonneg {N : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (a : Fin N → Fin N → ℝ) (σ : Equiv.Perm α) (pin : Option (α × Fin N))
    (π : Equiv.Perm α) : 0 ≤ rootedWalkWeight a σ pin π :=
  Finset.sum_nonneg fun _ _ ↦ by
    split_ifs
    · exact Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    · exact le_rfl

private lemma rootedMomentSum_nonneg {N : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (a : Fin N → Fin N → ℝ) (σ : Equiv.Perm α) (pin : Option (α × Fin N)) :
    0 ≤ rootedMomentSum a σ pin :=
  Finset.sum_nonneg fun _ _ ↦ rootedWalkWeight_nonneg a σ pin _

private lemma rootedMomentSum_empty {N : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (he : Fintype.card α = 0) (a : Fin N → Fin N → ℝ) (σ : Equiv.Perm α) :
    rootedMomentSum a σ none = 1 := by
  have hEmpty : IsEmpty α := Fintype.card_eq_zero_iff.mp he
  have hp : pairingPerms (Finset.univ : Finset α) = {1} := by
    ext π; simp [mem_pairingPerms, isPairingPerm_def, Equiv.ext_iff]
  have hw : (Finset.univ : Finset (α → Fin N)) = {IsEmpty.elim hEmpty} := by
    ext w; simp [funext_iff]
  have hval : walkValid σ 1 none (IsEmpty.elim hEmpty : α → Fin N) :=
    ⟨fun t ↦ hEmpty.elim t, trivial⟩
  rw [rootedMomentSum, hp, Finset.sum_singleton, rootedWalkWeight, hw, Finset.sum_singleton]
  simp only [hval, ↓reduceIte, Finset.univ_eq_empty_iff.mpr hEmpty, Finset.prod_empty]

private def cutPerm {α : Type} [DecidableEq α] (σ : Equiv.Perm α) (x₀ b : α) : Equiv.Perm α :=
  Equiv.swap b ((Equiv.swap x₀ (σ b) * σ) x₀) * (Equiv.swap x₀ (σ b) * σ)

private lemma cutPerm_x₀_b {α : Type} [DecidableEq α] (σ : Equiv.Perm α) {x₀ b : α} (hb : b ≠ x₀) :
    cutPerm σ x₀ b x₀ = b ∧ cutPerm σ x₀ b b = x₀ := by
  set σ₁ : Equiv.Perm α := Equiv.swap x₀ (σ b) * σ
  have h1b : σ₁ b = x₀ := by simp [σ₁]
  have h1x : σ₁ x₀ ≠ x₀ := fun h ↦ hb (σ₁.injective (h1b.trans h.symm))
  refine ⟨by rw [cutPerm, Equiv.Perm.mul_apply]; exact Equiv.swap_apply_right _ _, ?_⟩
  rw [cutPerm, Equiv.Perm.mul_apply, h1b]
  exact Equiv.swap_apply_of_ne_of_ne hb.symm h1x.symm

private lemma cutPerm_walk_eq {N : ℕ} {α : Type} [DecidableEq α] (σ : Equiv.Perm α) (x₀ b : α)
    {w : α → Fin N} (h1 : w x₀ = w (σ b)) (h2 : w b = w (σ x₀)) (y : α) :
    w (cutPerm σ x₀ b y) = w (σ y) := by
  have hswap (u v z : α) (huv : w u = w v) : w (Equiv.swap u v z) = w z := by
    by_cases hzu : z = u
    · rw [hzu, Equiv.swap_apply_left, huv]
    · by_cases hzv : z = v
      · rw [hzv, Equiv.swap_apply_right, huv]
      · rw [Equiv.swap_apply_of_ne_of_ne hzu hzv]
  set σ₁ : Equiv.Perm α := Equiv.swap x₀ (σ b) * σ
  have hσ₁ (z : α) : w (σ₁ z) = w (σ z) := hswap x₀ (σ b) (σ z) h1
  exact (hswap b (σ₁ x₀) (σ₁ y) (h2.trans (hσ₁ x₀).symm)).trans (hσ₁ y)

private lemma cutPerm_apply_of_interior {α : Type} [DecidableEq α] (σ : Equiv.Perm α)
    {x₀ b y : α} (hy0 : y ≠ x₀) (hyb : y ≠ b) (hsy0 : σ y ≠ x₀) (hsyb : σ y ≠ b) :
    cutPerm σ x₀ b y = σ y := by
  set σ₁ : Equiv.Perm α := Equiv.swap x₀ (σ b) * σ
  have h1y : σ₁ y = σ y := by
    simp [σ₁, Equiv.swap_apply_of_ne_of_ne hsy0 (fun h ↦ hyb (σ.injective h))]
  have hne : σ y ≠ σ₁ x₀ := fun h ↦ hy0 (σ₁.injective (h1y.trans h))
  rw [cutPerm, Equiv.Perm.mul_apply, h1y]
  exact Equiv.swap_apply_of_ne_of_ne hsyb hne

private def cutRestrict {α : Type} [DecidableEq α] (σ : Equiv.Perm α) {x₀ b : α} (hb : b ≠ x₀) :
    Equiv.Perm {t : α // t ≠ x₀ ∧ t ≠ b} :=
  (cutPerm σ x₀ b).subtypePerm fun t ↦ by
    obtain ⟨hx, hbx⟩ := cutPerm_x₀_b σ hb
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨fun h ↦ h1 (h ▸ hx), fun h ↦ h0 (h ▸ hbx)⟩
    · rintro ⟨h0, h1⟩
      exact ⟨fun h ↦ h1 ((cutPerm σ x₀ b).injective (h.trans hbx.symm)),
        fun h ↦ h0 ((cutPerm σ x₀ b).injective (h.trans hx.symm))⟩

/-- Cutting a single cycle `σ` at `{x₀, b}` splits `α \ {x₀, b}` into at most two disjoint
cycles: the orbits of `σ x₀` and `σ b` under `cutRestrict σ hb`. -/
private lemma cutRestrict_two_cycles {α : Type} [Finite α] [DecidableEq α]
    (σ : Equiv.Perm α) (hcyc : ∀ x y : α, σ.SameCycle x y) {x₀ b : α} (hb : b ≠ x₀) :
    let σ₀ := cutRestrict σ hb
    (∀ t : {t : α // t ≠ x₀ ∧ t ≠ b},
      (∃ h1 : σ x₀ ≠ x₀ ∧ σ x₀ ≠ b, σ₀.SameCycle ⟨σ x₀, h1⟩ t) ∨
      (∃ h2 : σ b ≠ x₀ ∧ σ b ≠ b, σ₀.SameCycle ⟨σ b, h2⟩ t)) ∧
    (∀ (h1 : σ x₀ ≠ x₀ ∧ σ x₀ ≠ b) (h2 : σ b ≠ x₀ ∧ σ b ≠ b),
      ¬ σ₀.SameCycle ⟨σ x₀, h1⟩ ⟨σ b, h2⟩) := by
  intro σ₀
  have hσ_ne (x : α) : σ x ≠ x := fun h ↦ hb ((hcyc x₀ b).eq_of_left
    ((hcyc x x₀).apply_eq_self_iff.mp h)).symm
  have hmem_step (y : α) (hy0 : y ≠ x₀) :
      ∃ m : ℕ, 0 < m ∧ ((σ ^ m) x₀ = y ∨ (σ ^ m) b = y) ∧
        ∀ r, 0 < r → r < m →
          (((σ ^ m) x₀ = y → (σ ^ r) x₀ ≠ x₀ ∧ (σ ^ r) x₀ ≠ b) ∧
           ((σ ^ m) b = y → (σ ^ r) b ≠ x₀ ∧ (σ ^ r) b ≠ b)) := by
    have hex : ∃ m : ℕ, 0 < m ∧ ((σ ^ m) x₀ = y ∨ (σ ^ m) b = y) := by
      obtain ⟨m, hm⟩ := (hcyc x₀ y).exists_nat_pow_eq
      exact ⟨m, Nat.pos_of_ne_zero fun h ↦ hy0 (by simpa [h] using hm.symm), Or.inl hm⟩
    let m := Nat.find hex
    obtain ⟨hm0, hm_eq⟩ := Nat.find_spec hex
    refine ⟨m, hm0, hm_eq, fun r hr0 hrm ↦ ⟨fun hmx ↦ ⟨?_, ?_⟩, fun hmb ↦ ⟨?_, ?_⟩⟩⟩
    · intro hrx
      have hspec : (σ ^ (m - r)) x₀ = y := by
        rw [← hrx, ← Equiv.Perm.mul_apply, ← pow_add, show m - r + r = m by omega, hmx]
      exact Nat.find_min hex (by omega) ⟨by omega, Or.inl hspec⟩
    · intro hrb
      have hspec : (σ ^ (m - r)) b = y := by
        rw [← hrb, ← Equiv.Perm.mul_apply, ← pow_add, show m - r + r = m by omega, hmx]
      exact Nat.find_min hex (by omega) ⟨by omega, Or.inr hspec⟩
    · intro hrx
      have hspec : (σ ^ (m - r)) x₀ = y := by
        rw [← hrx, ← Equiv.Perm.mul_apply, ← pow_add, show m - r + r = m by omega, hmb]
      exact Nat.find_min hex (by omega) ⟨by omega, Or.inl hspec⟩
    · intro hrb
      have hspec : (σ ^ (m - r)) b = y := by
        rw [← hrb, ← Equiv.Perm.mul_apply, ← pow_add, show m - r + r = m by omega, hmb]
      exact Nat.find_min hex (by omega) ⟨by omega, Or.inr hspec⟩
  have hpow_agree (u : α) (m : ℕ) (hm : 0 < m)
      (hclean : ∀ r, 0 < r → r ≤ m → (σ ^ r) u ≠ x₀ ∧ (σ ^ r) u ≠ b)
      (hu1 : σ u ≠ x₀ ∧ σ u ≠ b) :
      ∀ r, r < m → ((σ₀ ^ r) ⟨σ u, hu1⟩).val = (σ ^ (r + 1)) u := by
    intro r; induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [pow_succ', Equiv.Perm.mul_apply]
      change cutPerm σ x₀ b ((σ₀ ^ r) ⟨σ u, hu1⟩).val = _
      have hr1 := hclean (r + 1) (Nat.succ_pos r) (Nat.le_of_lt hr)
      have hr2 := hclean (r + 2) (Nat.succ_pos (r + 1)) hr
      rw [ih (Nat.lt_of_succ_lt hr), cutPerm_apply_of_interior σ hr1.1 hr1.2
        (by simpa [pow_succ'] using hr2.1) (by simpa [pow_succ'] using hr2.2)]
      simp [pow_succ']
  refine ⟨fun t ↦ ?_, fun h1 h2 hsame ↦ ?_⟩
  · obtain ⟨m, hm0, hmeq, hclean⟩ := hmem_step t.val t.property.1
    rcases hmeq with hmx | hmb
    · have hcl : ∀ r, 0 < r → r ≤ m → (σ ^ r) x₀ ≠ x₀ ∧ (σ ^ r) x₀ ≠ b := fun r hr0 hrm ↦ by
        rcases eq_or_lt_of_le hrm with rfl | hlt
        · exact hmx ▸ t.property
        · exact (hclean r hr0 hlt).1 hmx
      have h1 : σ x₀ ≠ x₀ ∧ σ x₀ ≠ b := by simpa using hcl 1 Nat.one_pos hm0
      left; refine ⟨h1, ⟨(m - 1 : ℕ), ?_⟩⟩
      rw [zpow_natCast]; apply Subtype.ext
      simpa [Nat.sub_add_cancel hm0, hmx] using
        hpow_agree x₀ m hm0 hcl h1 (m - 1) (Nat.sub_lt hm0 Nat.one_pos)
    · have hcl : ∀ r, 0 < r → r ≤ m → (σ ^ r) b ≠ x₀ ∧ (σ ^ r) b ≠ b := fun r hr0 hrm ↦ by
        rcases eq_or_lt_of_le hrm with rfl | hlt
        · exact hmb ▸ t.property
        · exact (hclean r hr0 hlt).2 hmb
      have h2 : σ b ≠ x₀ ∧ σ b ≠ b := by simpa using hcl 1 Nat.one_pos hm0
      right; refine ⟨h2, ⟨(m - 1 : ℕ), ?_⟩⟩
      rw [zpow_natCast]; apply Subtype.ext
      simpa [Nat.sub_add_cancel hm0, hmb] using
        hpow_agree b m hm0 hcl h2 (m - 1) (Nat.sub_lt hm0 Nat.one_pos)
  · let A₁ (y : {t : α // t ≠ x₀ ∧ t ≠ b}) : Prop :=
      ∃ r : ℕ, 0 < r ∧ (σ ^ r) x₀ = y.val ∧ ∀ j, 0 < j → j ≤ r → (σ ^ j) x₀ ≠ x₀ ∧ (σ ^ j) x₀ ≠ b
    have hA₁_start : A₁ ⟨σ x₀, h1⟩ := ⟨1, Nat.one_pos, by simp, fun j hj1 hj2 ↦ by
      have hj : j = 1 := by omega
      subst hj; simpa using h1⟩
    have hA₁_step (y : {t : α // t ≠ x₀ ∧ t ≠ b}) (hy : A₁ y) : A₁ (σ₀ y) := by
      obtain ⟨r, hr0, hry, hcl⟩ := hy
      by_cases hsb : σ y.val = b
      · have hcut : (σ₀ y).val = σ x₀ := by
          change cutPerm σ x₀ b y.val = σ x₀
          set σ₁ : Equiv.Perm α := Equiv.swap x₀ (σ b) * σ
          have h1y : σ₁ y.val = b := by
            rw [Equiv.Perm.mul_apply, hsb]; exact Equiv.swap_apply_of_ne_of_ne hb (hσ_ne b).symm
          have h1x : σ₁ x₀ = σ x₀ := by
            rw [Equiv.Perm.mul_apply]
            exact Equiv.swap_apply_of_ne_of_ne h1.1 (fun h ↦ hb.symm (σ.injective h))
          rw [cutPerm, Equiv.Perm.mul_apply, h1y, h1x]; exact Equiv.swap_apply_left _ _
        rw [show σ₀ y = ⟨σ x₀, h1⟩ from Subtype.ext hcut]; exact hA₁_start
      · have hsx : σ y.val ≠ x₀ := by
          intro h
          have hper : (σ ^ (r + 1)) x₀ = x₀ := by simpa [pow_succ', hry] using h
          obtain ⟨d, hd⟩ := (hcyc x₀ b).exists_nat_pow_eq
          have hmod : (σ ^ (d % (r + 1))) x₀ = b := by
            have hkp (k : ℕ) : (σ ^ ((r + 1) * k)) x₀ = x₀ := by
              induction k with
              | zero => simp
              | succ k ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
            have hstep : (σ ^ d) x₀ = (σ ^ (d % (r + 1))) x₀ := by
              conv_lhs => rw [← Nat.div_add_mod d (r + 1), add_comm, pow_add]
              rw [Equiv.Perm.mul_apply, hkp]
            exact hstep.symm.trans hd
          have hpos : 0 < d % (r + 1) :=
            Nat.pos_of_ne_zero fun hz ↦ hb (by simpa [hz] using hmod.symm)
          exact (hcl (d % (r + 1)) hpos (Nat.le_of_lt_succ (Nat.mod_lt d (by omega)))).2 hmod
        have hcut : (σ₀ y).val = σ y.val :=
            cutPerm_apply_of_interior σ y.property.1 y.property.2 hsx hsb
        refine ⟨r + 1, by omega, by simpa [pow_succ', hry] using hcut.symm, fun j hj0 hjle ↦ ?_⟩
        rcases eq_or_lt_of_le hjle with rfl | hlt
        · simpa [pow_succ', hry] using And.intro hsx hsb
        · exact hcl j hj0 (Nat.le_of_lt_succ hlt)
    have hA₁_pow (n : ℕ) : A₁ ((σ₀ ^ n) ⟨σ x₀, h1⟩) := by
      induction n with
      | zero => exact hA₁_start
      | succ n ih => simpa [pow_succ'] using hA₁_step _ ih
    obtain ⟨n, hn⟩ := hsame.exists_nat_pow_eq
    obtain ⟨r, hr0, hrb, hcl⟩ := hn ▸ hA₁_pow n
    have hb_eq : (σ ^ (r - 1)) x₀ = b := by
      apply σ.injective
      have : σ ((σ ^ (r - 1)) x₀) = (σ ^ r) x₀ := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hr0]
      exact this.trans hrb
    have hr1 : 0 < r - 1 := Nat.pos_of_ne_zero fun h ↦ hb (by simpa [h] using hb_eq.symm)
    exact (hcl (r - 1) hr1 (by omega)).2 hb_eq

/-- Merging two disjoint cycles of `σ₀` by multiplying on the left with a cross-cycle swap. -/
private lemma merge_two_cycles {β : Type} [Finite β] [DecidableEq β] (σ₀ : Equiv.Perm β)
    {c₁ c₂ s y : β} (hcov : ∀ t : β, σ₀.SameCycle c₁ t ∨ σ₀.SameCycle c₂ t)
    (hdisj : ¬ σ₀.SameCycle c₁ c₂) (hs : σ₀.SameCycle c₁ s) (hy : σ₀.SameCycle c₂ y) :
    ∀ u v : β, (Equiv.swap s y * σ₀).SameCycle u v := by
  let σ' : Equiv.Perm β := Equiv.swap s y * σ₀
  have hnsy : ¬ σ₀.SameCycle s y := fun h ↦ hdisj ((hs.trans h).trans hy.symm)
  have hstep (a b : β) (hab : ¬ σ₀.SameCycle a b) (u : β) (hau : σ₀.SameCycle a u) :
      (Equiv.swap a b * σ₀).SameCycle a u := by
    have hex : ∃ m : ℕ, (σ₀ ^ m) a = u := hau.exists_nat_pow_eq
    let m := Nat.find hex
    have hm : (σ₀ ^ m) a = u := Nat.find_spec hex
    have hagree : ∀ j ≤ m, ((Equiv.swap a b * σ₀) ^ j) a = (σ₀ ^ j) a := by
      intro j hj; induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
        have hnea : σ₀ ((σ₀ ^ j) a) ≠ a := fun h ↦ by
          have h1 : (σ₀ ^ (j + 1)) a = a := by simpa [pow_succ'] using h
          have h2 : (σ₀ ^ (m - (j + 1))) a = u := by
            rw [← h1, ← Equiv.Perm.mul_apply, ← pow_add,
              show m - (j + 1) + (j + 1) = m by omega, hm]
          exact Nat.find_min hex (by omega) h2
        have hneb : σ₀ ((σ₀ ^ j) a) ≠ b := fun h ↦ hab (by
          rw [← h]
          exact ⟨((j + 1 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply]⟩)
        simp [Equiv.swap_apply_of_ne_of_ne hnea hneb, pow_succ']
    exact ⟨m, by rw [zpow_natCast, hagree m le_rfl, hm]⟩
  have hlink : σ'.SameCycle s y := by
    have hpre : σ'.SameCycle s (σ₀⁻¹ s) := hstep s y hnsy (σ₀⁻¹ s) ⟨(-1 : ℤ), by simp⟩
    have hnxt : σ' (σ₀⁻¹ s) = y := by simp [σ']
    exact hpre.trans ⟨1, by simpa using hnxt⟩
  have hall (u : β) : σ'.SameCycle s u := by
    rcases hcov u with h1 | h2
    · exact hstep s y hnsy u (hs.symm.trans h1)
    · have hcomm : Equiv.swap y s = Equiv.swap s y := Equiv.swap_comm y s
      exact hlink.trans (by
        simpa [σ', hcomm] using hstep y s (fun h ↦ hnsy h.symm) u (hy.symm.trans h2))
  exact fun u v ↦ (hall u).symm.trans (hall v)

/-- The open arc strictly between `x₀` and `b` along a single-cycle permutation `σ`. -/
private def arcOf {α : Type} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x₀ b : α) :
    Finset α :=
  if hb : b ≠ x₀ then
    if h1 : σ x₀ ≠ x₀ ∧ σ x₀ ≠ b then
      Finset.univ.filter fun t : α ↦
        ∃ ht : t ≠ x₀ ∧ t ≠ b, (cutRestrict σ hb).SameCycle ⟨σ x₀, h1⟩ ⟨t, ht⟩
    else ∅
  else ∅

private lemma mem_arcOf_iff {α : Type} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    {x₀ b t : α} (hb : b ≠ x₀) :
    t ∈ arcOf σ x₀ b ↔
      ∃ (h1 : σ x₀ ≠ x₀ ∧ σ x₀ ≠ b) (ht : t ≠ x₀ ∧ t ≠ b),
        (cutRestrict σ hb).SameCycle ⟨σ x₀, h1⟩ ⟨t, ht⟩ := by
  unfold arcOf; rw [dite_eq_left hb]
  split_ifs with h1
  · simp [h1]
  · simp only [Finset.notMem_empty, false_iff]; rintro ⟨h1', _⟩; exact h1 h1'

private lemma arcOf_subset_erase {α : Type} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x₀ b : α) :
    arcOf σ x₀ b ⊆ (Finset.univ.erase x₀).erase b := by
  intro t ht
  by_cases hb : b ≠ x₀
  · obtain ⟨_, ht', _⟩ := (mem_arcOf_iff σ hb).mp ht
    exact Finset.mem_erase.mpr ⟨ht'.2, Finset.mem_erase.mpr ⟨ht'.1, Finset.mem_univ t⟩⟩
  · unfold arcOf at ht; simp only [hb, ↓reduceDIte] at ht; exact (Finset.notMem_empty _ ht).elim

/-- On a single cycle `σ`, `(arcOf σ x₀ b).card` uniquely determines `b ≠ x₀`. -/
private lemma arcOf_card_injective {α : Type} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (hcyc : ∀ x y : α, σ.SameCycle x y) (x₀ : α) :
    ∀ {b₁ b₂ : α}, b₁ ≠ x₀ → b₂ ≠ x₀ → (arcOf σ x₀ b₁).card = (arcOf σ x₀ b₂).card → b₁ = b₂ := by
  have hpow_eq (b : α) (hb : b ≠ x₀) : (σ ^ ((arcOf σ x₀ b).card + 1)) x₀ = b := by
    have hex : ∃ d : ℕ, 0 < d ∧ (σ ^ d) x₀ = b := by
      obtain ⟨d, hd⟩ := (hcyc x₀ b).exists_nat_pow_eq
      exact ⟨d, Nat.pos_of_ne_zero fun h ↦ hb (by simpa [h] using hd.symm), hd⟩
    let d := Nat.find hex
    have hd0 : 0 < d := (Nat.find_spec hex).1
    have hdb : (σ ^ d) x₀ = b := (Nat.find_spec hex).2
    have hmin (j : ℕ) (hj0 : 0 < j) (hjd : j < d) : (σ ^ j) x₀ ≠ x₀ ∧ (σ ^ j) x₀ ≠ b := by
      refine ⟨fun h ↦ ?_, fun h ↦ Nat.find_min hex hjd ⟨hj0, h⟩⟩
      have h2 : (σ ^ (d - j)) x₀ = b := by
        rw [← h, ← Equiv.Perm.mul_apply, ← pow_add, show d - j + j = d by omega, hdb]
      exact Nat.find_min hex (by omega) ⟨by omega, h2⟩
    have harc_eq : arcOf σ x₀ b = (Finset.Ico 1 d).image (fun j ↦ (σ ^ j) x₀) := by
      ext t; rw [mem_arcOf_iff σ hb, Finset.mem_image]
      by_cases hd1 : d = 1
      · have hbx : σ x₀ = b := by simpa [hd1] using hdb
        simp [hbx, hd1]
      · have h1 : σ x₀ ≠ x₀ ∧ σ x₀ ≠ b := by simpa using hmin 1 (by omega) (by omega)
        constructor
        · rintro ⟨_, ht, hsame⟩
          let σ₀ := cutRestrict σ hb
          have hcl (n : ℕ) : ∃ j, 1 ≤ j ∧ j < d ∧ ((σ₀ ^ n) ⟨σ x₀, h1⟩).val = (σ ^ j) x₀ := by
            induction n with
            | zero => exact ⟨1, le_rfl, by omega, by simp⟩
            | succ n ih =>
              obtain ⟨j, hj1, hjd, hjeq⟩ := ih
              have hstep : ((σ₀ ^ (n + 1)) ⟨σ x₀, h1⟩).val = cutPerm σ x₀ b ((σ ^ j) x₀) := by
                rw [pow_succ', Equiv.Perm.mul_apply]
                change cutPerm σ x₀ b ((σ₀ ^ n) ⟨σ x₀, h1⟩).val = _
                rw [hjeq]
              by_cases htop : j + 1 = d
              · refine ⟨1, le_rfl, by omega, hstep.trans ?_⟩
                set σ₁ : Equiv.Perm α := Equiv.swap x₀ (σ b) * σ
                have hsy : σ ((σ ^ j) x₀) = b := by
                  rw [← Equiv.Perm.mul_apply, ← pow_succ', htop, hdb]
                have hσne : σ b ≠ b := fun h ↦ hb ((hcyc x₀ b).eq_of_left
                  ((hcyc b x₀).apply_eq_self_iff.mp h)).symm
                have h1y : σ₁ ((σ ^ j) x₀) = b := by
                  rw [Equiv.Perm.mul_apply, hsy]; exact Equiv.swap_apply_of_ne_of_ne hb hσne.symm
                have h1x : σ₁ x₀ = σ x₀ := by
                  rw [Equiv.Perm.mul_apply]
                  exact Equiv.swap_apply_of_ne_of_ne h1.1 (fun h ↦ hb.symm (σ.injective h))
                rw [cutPerm, Equiv.Perm.mul_apply, h1y, h1x, Equiv.swap_apply_left, pow_one]
              · refine ⟨j + 1, by omega, by omega, hstep.trans ?_⟩
                rw [cutPerm_apply_of_interior σ (hmin j (by omega) hjd).1
                  (hmin j (by omega) hjd).2
                  (by simpa [pow_succ'] using (hmin (j + 1) (by omega) (by omega)).1)
                  (by simpa [pow_succ'] using (hmin (j + 1) (by omega) (by omega)).2)]
                simp [pow_succ']
          obtain ⟨n, hn⟩ := hsame.exists_nat_pow_eq
          obtain ⟨j, hj1, hjd, hjeq⟩ := hcl n
          exact ⟨j, Finset.mem_Ico.mpr ⟨hj1, hjd⟩, hjeq.symm.trans (congrArg Subtype.val hn)⟩
        · rintro ⟨j, hj, rfl⟩
          obtain ⟨hj1, hjd⟩ := Finset.mem_Ico.mp hj
          refine ⟨h1, hmin j (by omega) hjd, ⟨(j - 1 : ℕ), ?_⟩⟩
          rw [zpow_natCast]; apply Subtype.ext
          have hpow : ∀ r, r + 1 < d →
              ((cutRestrict σ hb ^ r) ⟨σ x₀, h1⟩).val = (σ ^ (r + 1)) x₀ := by
            intro r; induction r with
            | zero => intro _; simp
            | succ r ih =>
              intro hr
              rw [pow_succ', Equiv.Perm.mul_apply]
              change cutPerm σ x₀ b ((cutRestrict σ hb ^ r) _).val = _
              rw [ih (by omega), cutPerm_apply_of_interior σ
                (hmin (r + 1) (by omega) (by omega)).1 (hmin (r + 1) (by omega) (by omega)).2
                (by simpa [pow_succ'] using (hmin (r + 2) (by omega) hr).1)
                (by simpa [pow_succ'] using (hmin (r + 2) (by omega) hr).2)]
              simp [pow_succ']
          simpa [Nat.sub_add_cancel hj1] using hpow (j - 1) (by omega)
    have hinj : Set.InjOn (fun j ↦ (σ ^ j) x₀) (Finset.Ico 1 d : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      dsimp only at heq
      simp only [Finset.coe_Ico, Set.mem_Ico] at hj₁ hj₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hper : (σ ^ (j₂ - j₁)) x₀ = x₀ := by
          apply (σ ^ j₁).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, show j₁ + (j₂ - j₁) = j₂ by omega, heq]
        exact (hmin (j₂ - j₁) (by omega) (by omega)).1 hper
      · have hper : (σ ^ (j₁ - j₂)) x₀ = x₀ := by
          apply (σ ^ j₂).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, show j₂ + (j₁ - j₂) = j₁ by omega, heq.symm]
        exact (hmin (j₁ - j₂) (by omega) (by omega)).1 hper
    rw [harc_eq, Finset.card_image_of_injOn hinj, Nat.card_Ico, Nat.sub_add_cancel hd0, hdb]
  intro b₁ b₂ hb₁ hb₂ hceq; rw [← hpow_eq b₁ hb₁, ← hpow_eq b₂ hb₂, hceq]

/-- Non-crossing branch of the single-cycle recursion. -/
private lemma rootedMomentSum_nc_le {N : ℕ} {a : Fin N → Fin N → ℝ} {ρ' : ℝ}
    (hsym : ∀ u v, a u v = a v u) (hnn : ∀ u v, 0 ≤ a u v)
    (hrow : ∀ i, ∑ j : Fin N, a i j ≤ ρ') (k : ℕ) (M : ℕ → ℝ) (hM0 : ∀ m ≤ k, 0 ≤ M m)
    (hM : ∀ m ≤ k, ∀ (β : Type) [Fintype β] [DecidableEq β], Fintype.card β = 2 * m →
      ∀ (τ : Equiv.Perm β), (∀ x y : β, τ.SameCycle x y) →
      ∀ (pin : Option (β × Fin N)), (pin = none → m = 0) → rootedMomentSum a τ pin ≤ M m)
    {α : Type} [Fintype α] [DecidableEq α] (hcard : Fintype.card α = 2 * (k + 1))
    (σ : Equiv.Perm α) (hcyc : ∀ x y : α, σ.SameCycle x y) (x₀ : α) (i : Fin N) :
    ∑ π ∈ (pairingPerms (Finset.univ : Finset α)).filter
        (fun π ↦ ∀ t ∈ arcOf σ x₀ (π x₀), π t ∈ arcOf σ x₀ (π x₀)),
      rootedWalkWeight a σ (some (x₀, i)) π ≤
        ρ' * ∑ r : Fin (k + 1), M r.val * M (k - r.val) := by
  let Pnc := (pairingPerms (Finset.univ : Finset α)).filter
    (fun π ↦ ∀ t ∈ arcOf σ x₀ (π x₀), π t ∈ arcOf σ x₀ (π x₀))
  have hb_arc_card (π : Equiv.Perm α) (hπ : π ∈ Pnc) :
      ∃ r : Fin (k + 1), (arcOf σ x₀ (π x₀)).card = 2 * r.val := by
    have hP := (isPairingPerm_def _ _).mp ((mem_pairingPerms _ _).mp (Finset.mem_filter.mp hπ).1)
    have hnc := (Finset.mem_filter.mp hπ).2
    have hcard_even := (TauCeti.isPerfectMatching_iff.mpr
      ⟨fun t ↦ (hP.1 t (Finset.mem_univ t)).2.1,
        fun t ↦ (hP.1 t (Finset.mem_univ t)).2.2⟩).even_card_of_mapsTo hnc
    have hbne := (hP.1 x₀ (Finset.mem_univ x₀)).2.2
    have hle : (arcOf σ x₀ (π x₀)).card ≤ 2 * k := by
      have hc := Finset.card_le_card (arcOf_subset_erase σ x₀ (π x₀))
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbne, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, hcard] at hc
      omega
    obtain ⟨r, hr⟩ := hcard_even
    exact ⟨⟨r, by omega⟩, by dsimp; omega⟩
  have hpart : ∑ π ∈ Pnc, rootedWalkWeight a σ (some (x₀, i)) π =
      ∑ r : Fin (k + 1), ∑ π ∈ Pnc.filter (fun π ↦ (arcOf σ x₀ (π x₀)).card = 2 * r.val),
        rootedWalkWeight a σ (some (x₀, i)) π := by
    let g : Equiv.Perm α → Fin (k + 1) := fun π ↦
      if h : (arcOf σ x₀ (π x₀)).card / 2 < k + 1 then ⟨(arcOf σ x₀ (π x₀)).card / 2, h⟩
      else ⟨0, Nat.succ_pos k⟩
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin (k + 1))))
      (g := g) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext π; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hπ, hgr⟩
      obtain ⟨r', hr'⟩ := hb_arc_card π hπ
      have hlt : (arcOf σ x₀ (π x₀)).card / 2 < k + 1 := by omega
      have hge : g π = ⟨(arcOf σ x₀ (π x₀)).card / 2, hlt⟩ := by
        dsimp only [g]; rw [dite_eq_left hlt]
      have hval : (arcOf σ x₀ (π x₀)).card / 2 = r.val := congrArg Fin.val (hge.symm.trans hgr)
      exact ⟨hπ, by omega⟩
    · rintro ⟨hπ, hr'⟩
      have hlt : (arcOf σ x₀ (π x₀)).card / 2 < k + 1 := by omega
      have hge : g π = ⟨(arcOf σ x₀ (π x₀)).card / 2, hlt⟩ := by
        dsimp only [g]; rw [dite_eq_left hlt]
      exact ⟨hπ, hge.trans (Fin.ext (by dsimp; omega))⟩
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  set Q := Pnc.filter (fun π ↦ (arcOf σ x₀ (π x₀)).card = 2 * r.val)
  by_cases hQ : Q = ∅
  · rw [hQ, Finset.sum_empty]
    exact mul_nonneg (le_trans (Finset.sum_nonneg fun j _ ↦ hnn i j) (hrow i))
      (mul_nonneg (hM0 r.val (by omega)) (hM0 (k - r.val) (by omega)))
  · obtain ⟨π₀, hπ₀⟩ := Finset.ne_empty_iff_nonempty.mp hQ
    let b : α := π₀ x₀
    have hb_ne : b ≠ x₀ :=
      (((isPairingPerm_def _ _).mp ((mem_pairingPerms _ _).mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hπ₀).1).1)).1 x₀ (Finset.mem_univ x₀)).2.2
    have hQ_b : ∀ π ∈ Q, π x₀ = b := fun π hπ ↦ arcOf_card_injective σ hcyc x₀
      (((isPairingPerm_def _ _).mp ((mem_pairingPerms _ _).mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).1)).1 x₀ (Finset.mem_univ x₀)).2.2 hb_ne
      ((Finset.mem_filter.mp hπ).2.trans (Finset.mem_filter.mp hπ₀).2.symm)
    let σ₀ := cutRestrict σ hb_ne
    let C₁ := arcOf σ x₀ b
    let C₂ : Finset α := ((Finset.univ.erase x₀).erase b) \ C₁
    have hC₁_sub : C₁ ⊆ (Finset.univ.erase x₀).erase b := arcOf_subset_erase σ x₀ b
    have hC₁_card : Fintype.card C₁ = 2 * r.val := by
      rw [Fintype.card_coe]; exact (Finset.mem_filter.mp hπ₀).2
    have hC₂_card : Fintype.card C₂ = 2 * (k - r.val) := by
      rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_eq_left.mpr hC₁_sub,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb_ne, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, hcard,
        (Finset.mem_filter.mp hπ₀).2]; omega
    have hcut_C₁ (t : α) : cutPerm σ x₀ b t ∈ C₁ ↔ t ∈ C₁ := by
      rw [mem_arcOf_iff σ hb_ne, mem_arcOf_iff σ hb_ne]
      constructor
      · rintro ⟨h1, ht', hs⟩
        obtain ⟨hx, hbx⟩ := cutPerm_x₀_b σ hb_ne
        have ht : t ≠ x₀ ∧ t ≠ b := ⟨fun h ↦ ht'.2 (h ▸ hx), fun h ↦ ht'.1 (h ▸ hbx)⟩
        exact ⟨h1, ht, hs.trans (by
          have hstep : σ₀ ⟨t, ht⟩ = ⟨cutPerm σ x₀ b t, ht'⟩ := rfl
          exact (hstep ▸ (Equiv.Perm.sameCycle_apply_right (f := σ₀)).mpr
            Equiv.Perm.SameCycle.rfl).symm)⟩
      · rintro ⟨h1, ht, hs⟩
        exact ⟨h1, (σ₀ ⟨t, ht⟩).property, by simpa [σ₀, cutRestrict] using hs.trans ⟨1, rfl⟩⟩
    have hcut_C₂ (t : α) : cutPerm σ x₀ b t ∈ C₂ ↔ t ∈ C₂ := by
      obtain ⟨hx, hbx⟩ := cutPerm_x₀_b σ hb_ne
      simp only [C₂, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, hcut_C₁ t]
      constructor
      · rintro ⟨⟨htb, htx⟩, hnt⟩
        exact ⟨⟨fun h ↦ htx (h ▸ hbx), fun h ↦ htb (h ▸ hx)⟩, hnt⟩
      · rintro ⟨⟨htb, htx⟩, hnt⟩
        exact ⟨⟨fun h ↦ htx ((cutPerm σ x₀ b).injective (h.trans hx.symm)),
          fun h ↦ htb ((cutPerm σ x₀ b).injective (h.trans hbx.symm))⟩, hnt⟩
    let τ₁ : Equiv.Perm C₁ := (cutPerm σ x₀ b).subtypePerm hcut_C₁
    let τ₂ : Equiv.Perm C₂ := (cutPerm σ x₀ b).subtypePerm hcut_C₂
    have hτ₁_cyc : ∀ x y : C₁, τ₁.SameCycle x y := by
      intro x y
      obtain ⟨h1, hxt, hsx⟩ := (mem_arcOf_iff σ hb_ne).mp x.property
      obtain ⟨_, _, hsy⟩ := (mem_arcOf_iff σ hb_ne).mp y.property
      obtain ⟨n, hn⟩ := (hsx.symm.trans hsy).exists_nat_pow_eq
      refine ⟨n, ?_⟩; rw [zpow_natCast]; apply Subtype.ext
      have hp (m : ℕ) : ((τ₁ ^ m) x).val = ((σ₀ ^ m) ⟨x.val, hxt⟩).val := by
        induction m with
        | zero => rfl
        | succ m ih =>
          simp only [pow_succ', Equiv.Perm.mul_apply]; exact congrArg (cutPerm σ x₀ b) ih
      rw [hp n, hn]
    have hτ₂_cyc : ∀ x y : C₂, τ₂.SameCycle x y := by
      obtain ⟨hcov, _⟩ := cutRestrict_two_cycles σ hcyc hb_ne
      intro x y
      have hmemS (z : C₂) : z.val ≠ x₀ ∧ z.val ≠ b := by
        have := (Finset.mem_sdiff.mp z.property).1
        exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp this).2).1, (Finset.mem_erase.mp this).1⟩
      have h2of (z : C₂) :
          ∃ h2 : σ b ≠ x₀ ∧ σ b ≠ b, σ₀.SameCycle ⟨σ b, h2⟩ ⟨z.val, hmemS z⟩ := by
        rcases hcov ⟨z.val, hmemS z⟩ with ⟨h1, h⟩ | h
        · exact ((Finset.mem_sdiff.mp z.property).2
            ((mem_arcOf_iff σ hb_ne).mpr ⟨h1, hmemS z, h⟩)).elim
        · exact h
      obtain ⟨h2, hsx⟩ := h2of x; obtain ⟨_, hsy⟩ := h2of y
      obtain ⟨n, hn⟩ := (hsx.symm.trans hsy).exists_nat_pow_eq
      refine ⟨n, ?_⟩; rw [zpow_natCast]; apply Subtype.ext
      have hp (m : ℕ) : ((τ₂ ^ m) x).val = ((σ₀ ^ m) ⟨x.val, hmemS x⟩).val := by
        induction m with
        | zero => rfl
        | succ m ih =>
          simp only [pow_succ', Equiv.Perm.mul_apply]; exact congrArg (cutPerm σ x₀ b) ih
      rw [hp n, hn]
    let pin₁ (j : Fin N) : Option (C₁ × Fin N) :=
      if h : σ x₀ ∈ C₁ then some (⟨σ x₀, h⟩, j) else none
    let pin₂ : Option (C₂ × Fin N) :=
      if h : σ b ∈ C₂ then some (⟨σ b, h⟩, i) else none
    have hpin₁_none (j : Fin N) : pin₁ j = none → r.val = 0 := by
      intro hn; dsimp only [pin₁] at hn; split_ifs at hn with h
      by_contra hr0
      obtain ⟨t, ht⟩ := Finset.card_pos.mp
        (by rw [← Fintype.card_coe, hC₁_card]; omega : 0 < C₁.card)
      obtain ⟨h1, _, _⟩ := (mem_arcOf_iff σ hb_ne).mp ht
      exact h ((mem_arcOf_iff σ hb_ne).mpr ⟨h1, h1, Equiv.Perm.SameCycle.rfl⟩)
    have hpin₂_none : pin₂ = none → k - r.val = 0 := by
      intro hn; dsimp only [pin₂] at hn; split_ifs at hn with h
      by_contra hkr
      obtain ⟨t, ht⟩ := Finset.card_pos.mp
        (by rw [← Fintype.card_coe, hC₂_card]; omega : 0 < C₂.card)
      obtain ⟨hcov, hdisj⟩ := cutRestrict_two_cycles σ hcyc hb_ne
      have htS : t ≠ x₀ ∧ t ≠ b := by
        have := (Finset.mem_sdiff.mp ht).1
        exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp this).2).1, (Finset.mem_erase.mp this).1⟩
      rcases hcov ⟨t, htS⟩ with ⟨h1, hs⟩ | ⟨h2, _⟩
      · exact (Finset.mem_sdiff.mp ht).2 ((mem_arcOf_iff σ hb_ne).mpr ⟨h1, htS, hs⟩)
      · refine h (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h2.2,
          Finset.mem_erase.mpr ⟨h2.1, Finset.mem_univ _⟩⟩, fun hc ↦ ?_⟩)
        obtain ⟨h1, _, hs⟩ := (mem_arcOf_iff σ hb_ne).mp hc
        exact hdisj h1 h2 hs
    have hprod_split (f : α → ℝ) :
        ∏ t : α, f t = f x₀ * f b * (∏ t : C₁, f t.val) * (∏ t : C₂, f t.val) := by
      have hu : (Finset.univ : Finset α) = insert x₀ (insert b (C₁ ∪ C₂)) := by
        ext t; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, C₂,
          Finset.mem_sdiff, Finset.mem_erase, and_true, true_iff]
        by_cases h1 : t = x₀; · exact Or.inl h1
        by_cases h2 : t = b; · exact Or.inr (Or.inl h2)
        by_cases h3 : t ∈ C₁; · exact Or.inr (Or.inr (Or.inl h3))
        exact Or.inr (Or.inr (Or.inr ⟨⟨h2, h1⟩, h3⟩))
      have hx0_not : x₀ ∉ insert b (C₁ ∪ C₂) := by
        simp only [Finset.mem_insert, Finset.mem_union, not_or]
        exact ⟨hb_ne.symm, fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hC₁_sub h)).2).1 rfl,
          fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).2).1 rfl⟩
      have hb_not : b ∉ C₁ ∪ C₂ := by
        simp only [Finset.mem_union, not_or]
        exact ⟨fun h ↦ (Finset.mem_erase.mp (hC₁_sub h)).1 rfl,
          fun h ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl⟩
      rw [hu, Finset.prod_insert hx0_not, Finset.prod_insert hb_not,
        Finset.prod_union disjoint_sdiff_self_right, ← Finset.prod_coe_sort C₁,
        ← Finset.prod_coe_sort C₂]
      ring
    have hπ_factor (π : Equiv.Perm α) (hπ : π ∈ Q) :
        ∃ π₁ ∈ pairingPerms (Finset.univ : Finset C₁),
        ∃ π₂ ∈ pairingPerms (Finset.univ : Finset C₂),
          (∀ t : C₁, (π₁ t).val = π t.val) ∧ (∀ t : C₂, (π₂ t).val = π t.val) ∧
          rootedWalkWeight a σ (some (x₀, i)) π ≤
            ∑ j : Fin N, a i j * rootedWalkWeight a τ₁ (pin₁ j) π₁ *
              rootedWalkWeight a τ₂ pin₂ π₂ := by
      have hP := (isPairingPerm_def _ _).mp ((mem_pairingPerms _ _).mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).1)
      have hnc := (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2
      have hπ0 : π x₀ = b := hQ_b π hπ
      have hπb : π b = x₀ := by rw [← hπ0, (hP.1 x₀ (Finset.mem_univ _)).2.1]
      have hC₁_inv (t : α) : π t ∈ C₁ ↔ t ∈ C₁ := by
        dsimp only [C₁]; rw [← hπ0]
        constructor
        · intro ht; rw [← (hP.1 t (Finset.mem_univ t)).2.1]; exact hnc (π t) ht
        · exact fun ht ↦ hnc t ht
      have hC₂_inv (t : α) : π t ∈ C₂ ↔ t ∈ C₂ := by
        simp only [C₂, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, hC₁_inv t]
        constructor
        · rintro ⟨⟨htb, htx⟩, hnt⟩
          exact ⟨⟨fun h ↦ htx (h ▸ hπb), fun h ↦ htb (h ▸ hπ0)⟩, hnt⟩
        · rintro ⟨⟨htb, htx⟩, hnt⟩
          exact ⟨⟨fun h ↦ htx (π.injective (h.trans hπ0.symm)),
            fun h ↦ htb (π.injective (h.trans hπb.symm))⟩, hnt⟩
      let π₁ : Equiv.Perm C₁ := π.subtypePerm hC₁_inv
      let π₂ : Equiv.Perm C₂ := π.subtypePerm hC₂_inv
      have hπ₁_m : π₁ ∈ pairingPerms (Finset.univ : Finset C₁) := by
        rw [mem_pairingPerms, isPairingPerm_def]
        refine ⟨fun t _ ↦ ⟨Finset.mem_univ _, Subtype.ext (hP.1 t.val (Finset.mem_univ _)).2.1,
          fun h ↦ (hP.1 t.val (Finset.mem_univ _)).2.2 (congrArg Subtype.val h)⟩,
          fun t ht ↦ (ht (Finset.mem_univ t)).elim⟩
      have hπ₂_m : π₂ ∈ pairingPerms (Finset.univ : Finset C₂) := by
        rw [mem_pairingPerms, isPairingPerm_def]
        refine ⟨fun t _ ↦ ⟨Finset.mem_univ _, Subtype.ext (hP.1 t.val (Finset.mem_univ _)).2.1,
          fun h ↦ (hP.1 t.val (Finset.mem_univ _)).2.2 (congrArg Subtype.val h)⟩,
          fun t ht ↦ (ht (Finset.mem_univ t)).elim⟩
      refine ⟨π₁, hπ₁_m, π₂, hπ₂_m, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
      rw [rootedWalkWeight, ← Finset.sum_fiberwise_of_maps_to
        (g := fun w : α → Fin N ↦ w (σ x₀)) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      let Wj := (Finset.univ.filter fun w : α → Fin N ↦ w (σ x₀) = j).filter
        (walkValid σ π (some (x₀, i)))
      have hWj : (∑ w ∈ Finset.univ.filter (fun w : α → Fin N ↦ w (σ x₀) = j),
            if walkValid σ π (some (x₀, i)) w
            then ∏ t, Real.sqrt (a (w t) (w (σ t))) else 0) =
          ∑ w ∈ Wj, ∏ t, Real.sqrt (a (w t) (w (σ t))) :=
        (Finset.sum_filter _ _).symm
      rw [hWj, rootedWalkWeight, rootedWalkWeight, Finset.mul_sum]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_product']
      refine Finset.sum_le_sum_of_injOn
        (fun w : α → Fin N ↦ (fun t : C₁ ↦ w t.val, fun t : C₂ ↦ w t.val))
        ?_ (Finset.subset_univ _) ?_ ?_
      · intro w₁ hw₁ w₂ hw₂ heq
        have h1 := (Finset.mem_filter.mp hw₁).2
        have h1j := (Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).2
        have h2 := (Finset.mem_filter.mp hw₂).2
        have h2j := (Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).2
        have hp1 := congrArg Prod.fst heq; have hp2 := congrArg Prod.snd heq
        funext t
        by_cases ht0 : t = x₀; · rw [ht0, h1.2, h2.2]
        by_cases htb : t = b; · rw [htb, h1.1 b, h2.1 b, hπb, h1j, h2j]
        by_cases ht1 : t ∈ C₁; · exact congrFun hp1 ⟨t, ht1⟩
        exact congrFun hp2 ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
          ⟨htb, Finset.mem_erase.mpr ⟨ht0, Finset.mem_univ t⟩⟩, ht1⟩⟩
      · intro w hw
        have hvw := (Finset.mem_filter.mp hw).2
        have hwj : w (σ x₀) = j := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
        have hwb : w b = j := by rw [hvw.1 b, hπb, hwj]
        have hwsb : w (σ b) = i := by rw [← hvw.2, hvw.1 x₀, hπ0]
        have hcut_w (y : α) : w (cutPerm σ x₀ b y) = w (σ y) :=
          cutPerm_walk_eq σ x₀ b (hvw.2.trans hwsb.symm) (hwb.trans hwj.symm) y
        have hv1 : walkValid τ₁ π₁ (pin₁ j) (fun t : C₁ ↦ w t.val) := by
          refine ⟨fun t ↦ ?_, ?_⟩
          · change w t.val = w (cutPerm σ x₀ b (π t.val)); rw [hcut_w]; exact hvw.1 t.val
          · dsimp only [pin₁]; split_ifs
            · exact hwj
            · trivial
        have hv2 : walkValid τ₂ π₂ pin₂ (fun t : C₂ ↦ w t.val) := by
          refine ⟨fun t ↦ ?_, ?_⟩
          · change w t.val = w (cutPerm σ x₀ b (π t.val)); rw [hcut_w]; exact hvw.1 t.val
          · dsimp only [pin₂]; split_ifs
            · exact hwsb
            · trivial
        simp only [hv1, hv2, ↓reduceIte]
        rw [hprod_split (fun t ↦ Real.sqrt (a (w t) (w (σ t))))]
        have hfirst : Real.sqrt (a (w x₀) (w (σ x₀))) * Real.sqrt (a (w b) (w (σ b))) = a i j := by
          rw [hvw.2, hwj, hwb, hwsb, hsym j i, Real.mul_self_sqrt (hnn i j)]
        rw [hfirst, mul_assoc]
        have heq1 : (∏ t : C₁, Real.sqrt (a (w t.val) (w (σ t.val)))) =
            ∏ t : C₁, Real.sqrt (a (w t.val) (w (τ₁ t).val)) :=
          Finset.prod_congr rfl fun t _ ↦ by
            change _ = Real.sqrt (a (w t.val) (w (cutPerm σ x₀ b t.val))); rw [hcut_w]
        have heq2 : (∏ t : C₂, Real.sqrt (a (w t.val) (w (σ t.val)))) =
            ∏ t : C₂, Real.sqrt (a (w t.val) (w (τ₂ t).val)) :=
          Finset.prod_congr rfl fun t _ ↦ by
            change _ = Real.sqrt (a (w t.val) (w (cutPerm σ x₀ b t.val))); rw [hcut_w]
        rw [heq1, heq2]; exact le_of_eq (mul_assoc _ _ _).symm
      · rintro ⟨w₁, w₂⟩ _ _
        refine mul_nonneg (mul_nonneg (hnn i j) (by
            split_ifs
            · exact Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
            · exact le_rfl)) (by
            split_ifs
            · exact Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
            · exact le_rfl)
    choose f₁ hf₁ f₂ hf₂ heq₁ heq₂ hwt using hπ_factor
    calc ∑ π ∈ Q, rootedWalkWeight a σ (some (x₀, i)) π
        ≤ ∑ π ∈ Q.attach, ∑ j : Fin N, a i j *
            rootedWalkWeight a τ₁ (pin₁ j) (f₁ π.val π.property) *
            rootedWalkWeight a τ₂ pin₂ (f₂ π.val π.property) := by
            rw [← Finset.sum_attach Q]; exact Finset.sum_le_sum fun π _ ↦ hwt π.val π.property
      _ = ∑ j : Fin N, a i j * ∑ π ∈ Q.attach,
            rootedWalkWeight a τ₁ (pin₁ j) (f₁ π.val π.property) *
            rootedWalkWeight a τ₂ pin₂ (f₂ π.val π.property) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ j : Fin N, a i j *
            (rootedMomentSum a τ₁ (pin₁ j) * rootedMomentSum a τ₂ pin₂) := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hnn i j)
            rw [rootedMomentSum, rootedMomentSum, Finset.sum_mul_sum, ← Finset.sum_product']
            refine Finset.sum_le_sum_of_injOn (fun π : {x // x ∈ Q} ↦
                (f₁ π.val π.property, f₂ π.val π.property)) ?_
              (Finset.image_subset_iff.mpr fun π _ ↦
                Finset.mem_product.mpr ⟨hf₁ π.val π.property, hf₂ π.val π.property⟩)
              (fun _ _ ↦ le_rfl)
              (fun _ _ _ ↦ mul_nonneg (rootedWalkWeight_nonneg _ _ _ _)
                (rootedWalkWeight_nonneg _ _ _ _))
            intro π₁ _ π₂ _ heq
            have h1 : f₁ π₁.val π₁.property = f₁ π₂.val π₂.property := congrArg Prod.fst heq
            have h2 : f₂ π₁.val π₁.property = f₂ π₂.val π₂.property := congrArg Prod.snd heq
            apply Subtype.ext; apply Equiv.ext; intro t
            have hP1 := (isPairingPerm_def _ _).mp ((mem_pairingPerms _ _).mp
              (Finset.mem_filter.mp (Finset.mem_filter.mp π₁.property).1).1)
            have hP2 := (isPairingPerm_def _ _).mp ((mem_pairingPerms _ _).mp
              (Finset.mem_filter.mp (Finset.mem_filter.mp π₂.property).1).1)
            by_cases ht0 : t = x₀; · rw [ht0, hQ_b _ π₁.property, hQ_b _ π₂.property]
            by_cases htb : t = b
            · rw [htb, show π₁.val b =
                x₀ by rw [← hQ_b _ π₁.property, (hP1.1 x₀ (Finset.mem_univ _)).2.1],
                show π₂.val b = x₀ by rw [← hQ_b _ π₂.property, (hP2.1 x₀ (Finset.mem_univ _)).2.1]]
            by_cases ht1 : t ∈ C₁
            · rw [← heq₁ π₁.val π₁.property ⟨t, ht1⟩, ← heq₁ π₂.val π₂.property ⟨t, ht1⟩, h1]
            · have ht2 : t ∈ C₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
                ⟨htb, Finset.mem_erase.mpr ⟨ht0, Finset.mem_univ t⟩⟩, ht1⟩
              rw [← heq₂ π₁.val π₁.property ⟨t, ht2⟩, ← heq₂ π₂.val π₂.property ⟨t, ht2⟩, h2]
      _ ≤ ∑ j : Fin N, a i j * (M r.val * M (k - r.val)) := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hnn i j)
            exact mul_le_mul
              (hM r.val (by omega) C₁ hC₁_card τ₁ hτ₁_cyc (pin₁ j) (hpin₁_none j))
              (hM (k - r.val) (by omega) C₂ hC₂_card τ₂ hτ₂_cyc pin₂ hpin₂_none)
              (rootedMomentSum_nonneg _ _ _) (hM0 r.val (by omega))
      _ ≤ ρ' * (M r.val * M (k - r.val)) := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (hrow i)
              (mul_nonneg (hM0 r.val (by omega)) (hM0 (k - r.val) (by omega)))

/-- Crossing-chord branch of the single-cycle recursion. -/
private lemma rootedMomentSum_cross_le {N : ℕ} {a : Fin N → Fin N → ℝ} {c₂ : ℝ}
    (hsym : ∀ u v, a u v = a v u) (hnn : ∀ u v, 0 ≤ a u v)
    (hmax : ∀ i j, a i j ≤ c₂ / (N : ℝ)) (hc₂ : 0 ≤ c₂)
    (k : ℕ) (M : ℕ → ℝ) (hM0 : ∀ m ≤ k, 0 ≤ M m)
    (hM : ∀ m ≤ k, ∀ (β : Type) [Fintype β] [DecidableEq β], Fintype.card β = 2 * m →
      ∀ (τ : Equiv.Perm β), (∀ x y : β, τ.SameCycle x y) →
      ∀ (pin : Option (β × Fin N)), (pin = none → m = 0) → rootedMomentSum a τ pin ≤ M m)
    {α : Type} [Fintype α] [DecidableEq α] (hcard : Fintype.card α = 2 * (k + 1))
    (σ : Equiv.Perm α) (hcyc : ∀ x y : α, σ.SameCycle x y) (x₀ : α) (i : Fin N) :
    ∑ π ∈ (pairingPerms (Finset.univ : Finset α)).filter
        (fun π ↦ ¬ ∀ t ∈ arcOf σ x₀ (π x₀), π t ∈ arcOf σ x₀ (π x₀)),
      rootedWalkWeight a σ (some (x₀, i)) π ≤
        (8 * ((k + 1 : ℕ) : ℝ) ^ 3 * c₂ / (N : ℝ)) * M k := by
  let Pcr := (pairingPerms (Finset.univ : Finset α)).filter
    (fun π ↦ ¬ ∀ t ∈ arcOf σ x₀ (π x₀), π t ∈ arcOf σ x₀ (π x₀))
  have hcross_witness (π : Equiv.Perm α) (hπ : π ∈ Pcr) :
      ∃ s : α, s ∈ arcOf σ x₀ (π x₀) ∧ π s ∉ arcOf σ x₀ (π x₀) := by
    have hnot := (Finset.mem_filter.mp hπ).2; push Not at hnot; exact hnot
  let witness (π : Equiv.Perm α) : α × α × α :=
    if h : π ∈ Pcr then let s := Classical.choose (hcross_witness π h); (π x₀, s, π s)
    else (x₀, x₀, x₀)
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (α × α × α)))
    (g := witness) (fun _ _ ↦ Finset.mem_univ _)]
  have hcard_triples : ((Finset.univ : Finset (α × α × α)).card : ℝ) =
      8 * ((k + 1 : ℕ) : ℝ) ^ 3 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, hcard]; push_cast; ring
  have hbound_triple : ∀ trip ∈ (Finset.univ : Finset (α × α × α)),
      ∑ π ∈ Pcr.filter (fun π ↦ witness π = trip), rootedWalkWeight a σ (some (x₀, i)) π ≤
        (c₂ / (N : ℝ)) * M k := by
    rintro ⟨b, s, s'⟩ _
    set Q := Pcr.filter (fun π ↦ witness π = (b, s, s'))
    by_cases hQ : Q = ∅
    · rw [hQ, Finset.sum_empty]
      exact mul_nonneg (div_nonneg hc₂ (Nat.cast_nonneg N)) (hM0 k le_rfl)
    · obtain ⟨π₀, hπ₀⟩ := Finset.ne_empty_iff_nonempty.mp hQ
      have hπ₀_cr : π₀ ∈ Pcr := (Finset.mem_filter.mp hπ₀).1
      have hπ₀_P := (isPairingPerm_def _ _).mp ((mem_pairingPerms _ _).mp
        (Finset.mem_filter.mp hπ₀_cr).1)
      have hwit0 := (Finset.mem_filter.mp hπ₀).2
      simp only [witness, hπ₀_cr, ↓reduceDIte, Prod.mk.injEq] at hwit0
      rcases hwit0 with ⟨hb_eq, hs_eq, hs'_eq⟩
      have hb_ne : b ≠ x₀ := by rw [← hb_eq]; exact (hπ₀_P.1 x₀ (Finset.mem_univ _)).2.2
      have hs_arc : s ∈ arcOf σ x₀ b := by
        rw [← hb_eq, ← hs_eq]; exact (Classical.choose_spec (hcross_witness π₀ hπ₀_cr)).1
      have hs'_narc : s' ∉ arcOf σ x₀ b := by
        rw [← hb_eq, ← hs'_eq]; exact (Classical.choose_spec (hcross_witness π₀ hπ₀_cr)).2
      obtain ⟨h1, hs_S, hs_cyc⟩ := (mem_arcOf_iff σ hb_ne).mp hs_arc
      have hs'_S : s' ≠ x₀ ∧ s' ≠ b := by
        have hπ₀s : π₀ s = s' := by rw [← hs_eq]; exact hs'_eq
        refine ⟨fun h ↦ hs_S.2 (by
            have := congrArg π₀ (hπ₀s.trans h)
            rw [(hπ₀_P.1 s (Finset.mem_univ _)).2.1, hb_eq] at this; exact this),
          fun h ↦ hs_S.1 (by
            have := congrArg π₀ (hπ₀s.trans h)
            rw [(hπ₀_P.1 s (Finset.mem_univ _)).2.1, ← hb_eq,
              (hπ₀_P.1 x₀ (Finset.mem_univ _)).2.1] at this
            exact this)⟩
      let S' := {t : α // t ≠ x₀ ∧ t ≠ b}
      let σ₀ := cutRestrict σ hb_ne
      obtain ⟨hcov, hdisj⟩ := cutRestrict_two_cycles σ hcyc hb_ne
      have hs'_cyc : ∃ h2 : σ b ≠ x₀ ∧ σ b ≠ b, σ₀.SameCycle ⟨σ b, h2⟩ ⟨s', hs'_S⟩ := by
        rcases hcov ⟨s', hs'_S⟩ with ⟨h1', hc1⟩ | h2
        · exact (hs'_narc ((mem_arcOf_iff σ hb_ne).mpr ⟨h1', hs'_S, hc1⟩)).elim
        · exact h2
      obtain ⟨h2, hs'_c2⟩ := hs'_cyc
      let y : S' := σ₀ ⟨s', hs'_S⟩
      let σ' : Equiv.Perm S' := Equiv.swap ⟨s, hs_S⟩ y * σ₀
      have hσ'_cyc : ∀ u v : S', σ'.SameCycle u v :=
        merge_two_cycles σ₀
          (fun t ↦ (hcov t).imp (fun ⟨_, h⟩ ↦ h) (fun ⟨_, h⟩ ↦ h))
          (hdisj h1 h2) hs_cyc (hs'_c2.trans ⟨1, rfl⟩)
      have hS'_card : Fintype.card S' = 2 * k := by
        rw [Fintype.card_subtype]
        have hsub : Finset.univ.filter (fun t : α ↦ t ≠ x₀ ∧ t ≠ b) =
            (Finset.univ.erase x₀).erase b := by ext t; simp [and_comm]
        rw [hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb_ne, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, hcard]; omega
      have hQ_spec (π : Equiv.Perm α) (hπ : π ∈ Q) :
          ∃ π' ∈ pairingPerms (Finset.univ : Finset S'),
            (∀ t : S', (π' t).val = π t.val) ∧ π x₀ = b ∧
            rootedWalkWeight a σ (some (x₀, i)) π ≤
              (c₂ / (N : ℝ)) * rootedWalkWeight a σ' (some (⟨σ b, h2⟩, i)) π' := by
        have hπ_cr := (Finset.mem_filter.mp hπ).1
        have hP := (isPairingPerm_def _ _).mp ((mem_pairingPerms _ _).mp
          (Finset.mem_filter.mp hπ_cr).1)
        have hw := (Finset.mem_filter.mp hπ).2
        simp only [witness, hπ_cr, ↓reduceDIte, Prod.mk.injEq] at hw
        have hπ0 : π x₀ = b := hw.1
        have hπs : π s = s' := by rw [← hw.2.1]; exact hw.2.2
        have hπb : π b = x₀ := by rw [← hπ0, (hP.1 x₀ (Finset.mem_univ _)).2.1]
        have hS'_inv (t : α) : (π t ≠ x₀ ∧ π t ≠ b) ↔ (t ≠ x₀ ∧ t ≠ b) := by
          constructor
          · rintro ⟨ht0, htb⟩
            exact ⟨fun h ↦ htb (h ▸ hπ0), fun h ↦ ht0 (h ▸ hπb)⟩
          · rintro ⟨ht0, htb⟩
            exact ⟨fun h ↦ htb (π.injective (h.trans hπb.symm)),
              fun h ↦ ht0 (π.injective (h.trans hπ0.symm))⟩
        let π' : Equiv.Perm S' := π.subtypePerm hS'_inv
        have hπ'_m : π' ∈ pairingPerms (Finset.univ : Finset S') := by
          rw [mem_pairingPerms, isPairingPerm_def]
          refine ⟨fun t _ ↦ ⟨Finset.mem_univ _, Subtype.ext (hP.1 t.val (Finset.mem_univ _)).2.1,
            fun h ↦ (hP.1 t.val (Finset.mem_univ _)).2.2 (congrArg Subtype.val h)⟩,
            fun t ht ↦ (ht (Finset.mem_univ t)).elim⟩
        refine ⟨π', hπ'_m, fun _ ↦ rfl, hπ0, ?_⟩
        rw [rootedWalkWeight, rootedWalkWeight, Finset.mul_sum]
        let Wv := Finset.univ.filter (walkValid σ π (some (x₀, i)))
        have hWv : (∑ w : α → Fin N, if walkValid σ π (some (x₀, i)) w
              then ∏ t, Real.sqrt (a (w t) (w (σ t))) else 0) =
            ∑ w ∈ Wv, ∏ t, Real.sqrt (a (w t) (w (σ t))) :=
          (Finset.sum_filter _ _).symm
        rw [hWv]
        refine Finset.sum_le_sum_of_injOn (fun w : α → Fin N ↦ fun t : S' ↦ w t.val)
          ?_ (Finset.subset_univ _) ?_ ?_
        · intro w₁ hw₁ w₂ hw₂ heq
          have hv1 := (Finset.mem_filter.mp hw₁).2; have hv2 := (Finset.mem_filter.mp hw₂).2
          funext t
          by_cases ht0 : t = x₀; · rw [ht0, hv1.2, hv2.2]
          by_cases htb : t = b
          · rw [htb, hv1.1 b, hv2.1 b, hπb]; exact congrFun heq ⟨σ x₀, h1⟩
          · exact congrFun heq ⟨t, ht0, htb⟩
        · intro w hw
          have hv := (Finset.mem_filter.mp hw).2
          have hwsb : w (σ b) = i := by rw [← hv.2, hv.1 x₀, hπ0]
          have hwb : w b = w (σ x₀) := by rw [hv.1 b, hπb]
          have hcut_w (z : α) : w (cutPerm σ x₀ b z) = w (σ z) :=
            cutPerm_walk_eq σ x₀ b (hv.2.trans hwsb.symm) hwb z
          have hsw : w s = w y.val := by
            change w s = w (cutPerm σ x₀ b s'); rw [hcut_w, ← hπs]; exact hv.1 s
          have hσ'_w (t : S') : w (σ' t).val = w (σ t.val) := by
            have hswap (z : S') : w (Equiv.swap ⟨s, hs_S⟩ y z).val = w z.val := by
              by_cases hz1 : z = ⟨s, hs_S⟩
              · rw [hz1, Equiv.swap_apply_left]; exact hsw.symm
              · by_cases hz2 : z = y
                · rw [hz2, Equiv.swap_apply_right]; exact hsw
                · rw [Equiv.swap_apply_of_ne_of_ne hz1 hz2]
            exact (hswap (σ₀ t)).trans (hcut_w t.val)
          have hv' : walkValid σ' π' (some (⟨σ b, h2⟩, i)) (fun t : S' ↦ w t.val) :=
            ⟨fun t ↦ by change w t.val = w (σ' (π' t)).val; rw [hσ'_w]; exact hv.1 t.val, hwsb⟩
          simp only [hv', ↓reduceIte]
          have hsplit : (∏ t : α, Real.sqrt (a (w t) (w (σ t)))) =
              a (w x₀) (w (σ x₀)) * ∏ t : S', Real.sqrt (a (w t.val) (w (σ' t).val)) := by
            have hu : (Finset.univ : Finset α) =
                insert x₀ (insert b (Finset.univ.filter fun t : α ↦ t ≠ x₀ ∧ t ≠ b)) := by
              ext t; simp; tauto
            have hx0n : x₀ ∉ insert b (Finset.univ.filter fun t : α ↦ t ≠ x₀ ∧ t ≠ b) := by
              simp [hb_ne.symm]
            have hbn : b ∉ Finset.univ.filter (fun t : α ↦ t ≠ x₀ ∧ t ≠ b) := by simp
            rw [hu, Finset.prod_insert hx0n, Finset.prod_insert hbn, ← mul_assoc]
            congr 1
            · rw [hwb, hwsb, hv.2, hsym (w (σ x₀)) i, Real.mul_self_sqrt (hnn _ _)]
            · refine Finset.prod_bij (fun (t : α) ht ↦ (⟨t, (Finset.mem_filter.mp ht).2⟩ : S'))
                (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
                (fun t _ ↦ ⟨t.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.property⟩, rfl⟩)
                (fun t ht ↦ by rw [hσ'_w ⟨t, (Finset.mem_filter.mp ht).2⟩])
          rw [hsplit]
          exact mul_le_mul_of_nonneg_right (hmax _ _)
            (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
        · intro w' _ _
          refine mul_nonneg (div_nonneg hc₂ (Nat.cast_nonneg N)) (by
            split_ifs
            · exact Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
            · exact le_rfl)
      choose f' hf' heq' hπ0' hwt using hQ_spec
      calc ∑ π ∈ Q, rootedWalkWeight a σ (some (x₀, i)) π
          ≤ ∑ π ∈ Q.attach, (c₂ / (N : ℝ)) *
              rootedWalkWeight a σ' (some (⟨σ b, h2⟩, i)) (f' π.val π.property) := by
              rw [← Finset.sum_attach Q]; exact Finset.sum_le_sum fun π _ ↦ hwt π.val π.property
        _ = (c₂ / (N : ℝ)) * ∑ π ∈ Q.attach,
              rootedWalkWeight a σ' (some (⟨σ b, h2⟩, i)) (f' π.val π.property) :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ (c₂ / (N : ℝ)) * rootedMomentSum a σ' (some (⟨σ b, h2⟩, i)) := by
              refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hc₂ (Nat.cast_nonneg N))
              rw [rootedMomentSum]
              refine Finset.sum_le_sum_of_injOn (fun π : {x // x ∈ Q} ↦ f' π.val π.property) ?_
                (Finset.image_subset_iff.mpr fun π _ ↦ hf' π.val π.property) (fun _ _ ↦ le_rfl)
                (fun _ _ _ ↦ rootedWalkWeight_nonneg _ _ _ _)
              intro π₁ _ π₂ _ heq
              have hfeq : f' π₁.val π₁.property = f' π₂.val π₂.property := heq
              apply Subtype.ext; apply Equiv.ext; intro t
              have hP1 := (isPairingPerm_def _ _).mp ((mem_pairingPerms _ _).mp
                (Finset.mem_filter.mp (Finset.mem_filter.mp π₁.property).1).1)
              have hP2 := (isPairingPerm_def _ _).mp ((mem_pairingPerms _ _).mp
                (Finset.mem_filter.mp (Finset.mem_filter.mp π₂.property).1).1)
              by_cases ht0 : t = x₀; · rw [ht0, hπ0' _ π₁.property, hπ0' _ π₂.property]
              by_cases htb : t = b
              · rw [htb, show π₁.val b =
                  x₀ by rw [← hπ0' _ π₁.property, (hP1.1 x₀ (Finset.mem_univ _)).2.1],
                  show π₂.val b =
                      x₀ by rw [← hπ0' _ π₂.property, (hP2.1 x₀ (Finset.mem_univ _)).2.1]]
              · rw [← heq' π₁.val π₁.property ⟨t, ht0, htb⟩, ← heq' π₂.val π₂.property ⟨t, ht0,
                  htb⟩, hfeq]
        _ ≤ (c₂ / (N : ℝ)) * M k :=
              mul_le_mul_of_nonneg_left (hM k le_rfl S' hS'_card σ' hσ'_cyc
                (some (⟨σ b, h2⟩, i)) (by simp)) (div_nonneg hc₂ (Nat.cast_nonneg N))
  calc ∑ trip : α × α × α, ∑ π ∈ Pcr.filter (fun π ↦ witness π = trip),
          rootedWalkWeight a σ (some (x₀, i)) π
      ≤ ∑ _trip : α × α × α, (c₂ / (N : ℝ)) * M k := Finset.sum_le_sum hbound_triple
    _ = (8 * ((k + 1 : ℕ) : ℝ) ^ 3 * c₂ / (N : ℝ)) * M k := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_triples]; ring

/-- Closed-form Catalan bound solving the single-cycle recursion. -/
private lemma rootedMomentSum_le_catalan {N : ℕ} {a : Fin N → Fin N → ℝ} {ρ' c₂ ε : ℝ}
    (hsym : ∀ u v, a u v = a v u) (hnn : ∀ u v, 0 ≤ a u v)
    (hrow : ∀ i, ∑ j : Fin N, a i j ≤ ρ') (hmax : ∀ i j, a i j ≤ c₂ / (N : ℝ))
    (hρ' : 0 ≤ ρ') (hc₂ : 0 ≤ c₂) (hε : 0 ≤ ε) (k : ℕ)
    (hsmall : 8 * (k : ℝ) ^ 3 * c₂ / (N : ℝ) ≤ ε * ρ') :
    ∀ m ≤ k, ∀ (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = 2 * m →
      ∀ (σ : Equiv.Perm α), (∀ x y : α, σ.SameCycle x y) →
      ∀ (pin : Option (α × Fin N)), (pin = none → m = 0) →
        rootedMomentSum a σ pin ≤ (catalan m : ℝ) * ((1 + ε) * ρ') ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      intro _ α _ _ hcard σ _ pin _
      have hEmp : IsEmpty α := Fintype.card_eq_zero_iff.mp (by simpa using hcard)
      have hnone : pin = none := by
        cases pin with
        | none => rfl
        | some p => exact False.elim (hEmp.false p.1)
      rw [hnone, rootedMomentSum_empty Fintype.card_eq_zero]; simp
    | succ m =>
      intro hmk α _ _ hcard σ hcyc pin hpin
      cases pin with
      | none => exact absurd (hpin rfl) (Nat.succ_ne_zero m)
      | some p =>
        rcases p with ⟨x₀, i⟩
        let M (r : ℕ) : ℝ := (catalan r : ℝ) * ((1 + ε) * ρ') ^ r
        have hM0 (r : ℕ) (_ : r ≤ m) : 0 ≤ M r := by positivity
        have hih : ∀ r ≤ m, ∀ (β : Type) [Fintype β] [DecidableEq β], Fintype.card β = 2 * r →
            ∀ (τ : Equiv.Perm β), (∀ x y : β, τ.SameCycle x y) →
            ∀ (pin : Option (β × Fin N)), (pin = none → r = 0) →
              rootedMomentSum a τ pin ≤ M r :=
          fun r hr β _ _ hcb τ hct q hq ↦ ih r (by omega) (by omega) β hcb τ hct q hq
        have hrec : rootedMomentSum a σ (some (x₀, i)) ≤
            ρ' * ∑ r : Fin (m + 1), M r.val * M (m - r.val) +
              (8 * ((m + 1 : ℕ) : ℝ) ^ 3 * c₂ / (N : ℝ)) * M m := by
          rw [rootedMomentSum, ← Finset.sum_filter_add_sum_filter_not _
            (fun π ↦ ∀ t ∈ arcOf σ x₀ (π x₀), π t ∈ arcOf σ x₀ (π x₀))]
          exact add_le_add
            (rootedMomentSum_nc_le hsym hnn hrow m M hM0 hih hcard σ hcyc x₀ i)
            (rootedMomentSum_cross_le hsym hnn hmax hc₂ m M hM0 hih hcard σ hcyc x₀ i)
        have hcat_sum : ∑ r : Fin (m + 1), M r.val * M (m - r.val) =
            (catalan (m + 1) : ℝ) * ((1 + ε) * ρ') ^ m := by
          have hterm (r : Fin (m + 1)) : M r.val * M (m - r.val) =
              ((catalan r.val * catalan (m - r.val) : ℕ) : ℝ) * ((1 + ε) * ρ') ^ m := by
            dsimp only [M]; push_cast
            rw [show (catalan r.val : ℝ) * ((1 + ε) * ρ') ^ r.val *
                ((catalan (m - r.val) : ℝ) * ((1 + ε) * ρ') ^ (m - r.val)) =
                (catalan r.val : ℝ) * (catalan (m - r.val) : ℝ) *
                  (((1 + ε) * ρ') ^ r.val * ((1 + ε) * ρ') ^ (m - r.val)) by ring,
              ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt)]
          simp_rw [hterm, ← Finset.sum_mul, ← Nat.cast_sum]
          congr 2; exact (catalan_succ m).symm
        have hcat_mono : (catalan m : ℝ) ≤ (catalan (m + 1) : ℝ) := by
          exact_mod_cast (by
            rw [catalan_succ]
            calc catalan m
                = catalan (0 : Fin (m + 1)).val * catalan (m - (0 : Fin (m + 1)).val) := by simp
              _ ≤ ∑ r : Fin (m + 1), catalan r.val * catalan (m - r.val) :=
                  Finset.single_le_sum
                    (f := fun r : Fin (m + 1) ↦ catalan r.val * catalan (m - r.val))
                    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin (m + 1)))
            : catalan m ≤ catalan (m + 1))
        have hsm_m : 8 * ((m + 1 : ℕ) : ℝ) ^ 3 * c₂ / (N : ℝ) ≤ ε * ρ' := by
          have hmle : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
          calc 8 * ((m + 1 : ℕ) : ℝ) ^ 3 * c₂ / (N : ℝ)
              ≤ 8 * (k : ℝ) ^ 3 * c₂ / (N : ℝ) := by gcongr
            _ ≤ ε * ρ' := hsmall
        calc rootedMomentSum a σ (some (x₀, i))
            ≤ ρ' * ∑ r : Fin (m + 1), M r.val * M (m - r.val) +
                (8 * ((m + 1 : ℕ) : ℝ) ^ 3 * c₂ / (N : ℝ)) * M m := hrec
          _ = ρ' * ((catalan (m + 1) : ℝ) * ((1 + ε) * ρ') ^ m) +
                (8 * ((m + 1 : ℕ) : ℝ) ^ 3 * c₂ / (N : ℝ)) *
                  ((catalan m : ℝ) * ((1 + ε) * ρ') ^ m) := by rw [hcat_sum]
          _ ≤ ρ' * ((catalan (m + 1) : ℝ) * ((1 + ε) * ρ') ^ m) +
                (ε * ρ') * ((catalan (m + 1) : ℝ) * ((1 + ε) * ρ') ^ m) := by gcongr
          _ = (catalan (m + 1) : ℝ) * ((1 + ε) * ρ') ^ (m + 1) := by rw [pow_succ]; ring

/-- For Hermitian `A` and `k ≥ 1`, `‖A‖ ^ (2 * k) ≤ Re Tr(A ^ (2 * k))`. -/
theorem opNorm_pow_two_mul_le_re_trace {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {k : ℕ} (hk : 0 < k) :
    ‖A‖ ^ (2 * k) ≤ ((A ^ (2 * k)).trace).re :=
  hA.l2_opNorm_pow_two_mul_le_re_trace_pow_two_mul k fun h ↦ absurd h hk.ne'

/-- For Hermitian `A` and `k ≥ 1`, `Re Tr(A ^ (2 * k)) ≤ N * ‖A‖ ^ (2 * k)`. -/
theorem re_trace_pow_two_mul_le_card_mul_opNorm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (_hA : A.IsHermitian) {k : ℕ} (hk : 0 < k) :
    ((A ^ (2 * k)).trace).re ≤ (N : ℝ) * ‖A‖ ^ (2 * k) :=
  calc ((A ^ (2 * k)).trace).re
      ≤ ‖(A ^ (2 * k)).trace‖ := Complex.re_le_norm _
    _ ≤ (Fintype.card (Fin N) : ℝ) * ‖A ^ (2 * k)‖ :=
        Matrix.norm_trace_le_card_mul_l2_opNorm _
    _ ≤ (N : ℝ) * ‖A‖ ^ (2 * k) := by
        rw [Fintype.card_fin]
        exact mul_le_mul_of_nonneg_left (norm_pow_le' A (Nat.mul_pos two_pos hk))
          (Nat.cast_nonneg N)

/-- **Macroscopic even trace moment bound** for generalized Gaussian profile matrices. -/
theorem integral_re_trace_pow_two_mul_gaussianProfileMatrix_le {N k : ℕ}
    {a : Fin N → Fin N → ℝ} {ρ' c₂ ε : ℝ}
    (hsym : ∀ u v, a u v = a v u) (hnn : ∀ u v, 0 ≤ a u v)
    (hrow : ∀ i, ∑ j : Fin N, a i j ≤ ρ') (hmax : ∀ i j, a i j ≤ c₂ / (N : ℝ))
    (hρ' : 0 ≤ ρ') (hc₂ : 0 ≤ c₂) (hε : 0 ≤ ε) (hk : 0 < k)
    (hsmall : 8 * (k : ℝ) ^ 3 * c₂ / (N : ℝ) ≤ ε * ρ') :
    ∫ g, ((gaussianProfileMatrix a g ^ (2 * k)).trace).re ∂gaussianMatrixMeasure N ≤
      (N : ℝ) * (catalan k : ℝ) * ((1 + ε) * ρ') ^ k := by
  have h2k : 2 * k ≠ 0 := by omega
  have htr (g : Fin N × Fin N → ℝ) :
      (gaussianProfileMatrix a g ^ (2 * k)).trace =
        ∑ w : Fin (2 * k) → Fin N,
          ∏ t : Fin (2 * k), gaussianProfileMatrix a g (w t) (w (finRotate (2 * k) t)) :=
    Matrix.trace_pow_eq_sum_prod (gaussianProfileMatrix a g) h2k
  have hint : Integrable (fun g ↦ (gaussianProfileMatrix a g ^ (2 * k)).trace)
      (gaussianMatrixMeasure N) := by
    simp_rw [htr]
    exact integrable_finsetSum Finset.univ fun w _ ↦
      integrable_prod_gaussianProfileMatrix a Finset.univ w (w ∘ finRotate (2 * k))
  change ∫ g, Complex.reCLM ((gaussianProfileMatrix a g ^ (2 * k)).trace)
      ∂gaussianMatrixMeasure N ≤ _
  rw [Complex.reCLM.integral_comp_comm hint]
  have hval : ∫ g, (gaussianProfileMatrix a g ^ (2 * k)).trace ∂gaussianMatrixMeasure N =
      ((∑ i : Fin N, rootedMomentSum a (finRotate (2 * k)) (some (⟨0, by omega⟩, i)) : ℝ) : ℂ) := by
    simp_rw [htr]
    rw [integral_finsetSum Finset.univ
      (f := fun (w : Fin (2 * k) → Fin N) g ↦
        ∏ t : Fin (2 * k), gaussianProfileMatrix a g (w t) (w (finRotate (2 * k) t)))
      fun w _ ↦ integrable_prod_gaussianProfileMatrix a Finset.univ w (w ∘ finRotate (2 * k))]
    simp_rw [integral_prod_gaussianProfileMatrix_eq_sum_pairings hsym hnn]
    rw [Finset.sum_comm]
    simp only [rootedMomentSum, rootedWalkWeight, Complex.ofReal_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π hπ ↦ ?_
    have hP := (isPairingPerm_def _ _).mp ((mem_pairingPerms _ _).mp hπ)
    have hiff (w : Fin (2 * k) → Fin N) :
        (∀ t ∈ (Finset.univ : Finset (Fin (2 * k))),
            w t = w (finRotate (2 * k) (π t)) ∧ w (finRotate (2 * k) t) = w (π t)) ↔
          ∀ t, w t = w (finRotate (2 * k) (π t)) := by
      constructor
      · intro h t; exact (h t (Finset.mem_univ t)).1
      · intro h t _
        exact ⟨h t, by simpa [(hP.1 t (Finset.mem_univ t)).2.1] using (h (π t)).symm⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun w : Fin (2 * k) → Fin N ↦ w ⟨0, by omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrhs : (∑ w : Fin (2 * k) → Fin N,
          ((if walkValid (finRotate (2 * k)) π (some (⟨0, by omega⟩, i)) w
            then ∏ t, Real.sqrt (a (w t) (w (finRotate (2 * k) t))) else 0 : ℝ) : ℂ)) =
        ∑ w ∈ Finset.univ.filter (fun w : Fin (2 * k) → Fin N ↦ w ⟨0, by omega⟩ = i),
          ((if walkValid (finRotate (2 * k)) π (some (⟨0, by omega⟩, i)) w
            then ∏ t, Real.sqrt (a (w t) (w (finRotate (2 * k) t))) else 0 : ℝ) : ℂ) :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun w _ hw ↦ by
        have hne : w ⟨0, by omega⟩ ≠ i := by simpa using hw
        simp [walkValid, hne]).symm
    rw [hrhs]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw0 := (Finset.mem_filter.mp hw).2
    simp only [hiff w, walkValid, hw0, and_true]; split_ifs <;> simp
  rw [hval]; simp only [Complex.reCLM_apply, Complex.ofReal_re]
  have hrot_cyc : ∀ x y : Fin (2 * k), (finRotate (2 * k)).SameCycle x y := by
    have hc := isCycle_finRotate_of_le (by omega : 2 ≤ 2 * k)
    have hsup := supportFinset_finRotate_of_le (by omega : 2 ≤ 2 * k)
    exact fun x y ↦ hc.sameCycle
      (Equiv.Perm.mem_supportFinset_iff.mp (by rw [hsup]; exact Finset.mem_univ x))
      (Equiv.Perm.mem_supportFinset_iff.mp (by rw [hsup]; exact Finset.mem_univ y))
  have hterm (i : Fin N) :
      rootedMomentSum a (finRotate (2 * k)) (some (⟨0, by omega⟩, i)) ≤
        (catalan k : ℝ) * ((1 + ε) * ρ') ^ k :=
    rootedMomentSum_le_catalan hsym hnn hrow hmax hρ' hc₂ hε k hsmall k le_rfl
      (Fin (2 * k)) (Fintype.card_fin _) (finRotate (2 * k)) hrot_cyc _ (by simp)
  calc ∑ i : Fin N, rootedMomentSum a (finRotate (2 * k)) (some (⟨0, by omega⟩, i))
      ≤ ∑ _i : Fin N, (catalan k : ℝ) * ((1 + ε) * ρ') ^ k := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (N : ℝ) * (catalan k : ℝ) * ((1 + ε) * ρ') ^ k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Superpolynomial macroscopic operator-norm tail bound** for generalized Gaussian profile
matrices: for any profile sequence `a N` with row sums `≤ ρ + c₃ / N` and entries `≤ c₂ / N`,
every `δ > 0`, and every `D : ℕ`, eventually `P(2 √ρ + δ < ‖A_N‖) ≤ N⁻ᴰ`. -/
theorem measure_opNorm_gt_le_inv_pow_gaussianProfileMatrix
    {ρ c₂ c₃ δ : ℝ} (hρ : 0 < ρ) (hc₂ : 0 ≤ c₂) (hδ : 0 < δ)
    (a : (N : ℕ) → Fin N → Fin N → ℝ)
    (hsym : ∀ N u v, a N u v = a N v u) (hnn : ∀ N u v, 0 ≤ a N u v)
    (hrow : ∀ N i, ∑ j : Fin N, a N i j ≤ ρ + c₃ / (N : ℝ))
    (hmax : ∀ N i j, a N i j ≤ c₂ / (N : ℝ)) (D : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      gaussianMatrixMeasure N
        {g | 2 * Real.sqrt ρ + δ < ‖gaussianProfileMatrix (a N) g‖} ≤
          ENNReal.ofReal ((N : ℝ)⁻¹ ^ D) := by
  let R : ℝ := 2 * Real.sqrt ρ + δ
  let R₀ : ℝ := 2 * Real.sqrt ρ + δ / 2
  have hR₀_pos : 0 < R₀ := by positivity
  have hR_gt : R₀ < R := by dsimp only [R, R₀]; linarith
  have hratio_gt : 1 < R / R₀ := (one_lt_div hR₀_pos).mpr hR_gt
  have hlog_pos : 0 < Real.log (R / R₀) := Real.log_pos hratio_gt
  have hR₀_sq : 4 * ρ < R₀ ^ 2 := by
    have : 2 * Real.sqrt ρ < R₀ := by dsimp only [R₀]; linarith
    have := pow_lt_pow_left₀ this (by positivity) two_ne_zero
    rwa [mul_pow, Real.sq_sqrt hρ.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
  let ρ' : ℝ := (4 * ρ + R₀ ^ 2) / 8
  have hρ'_gt : ρ < ρ' := by dsimp only [ρ']; linarith
  have hρ'_pos : 0 < ρ' := hρ.trans hρ'_gt
  have h4ρ'_lt : 4 * ρ' < R₀ ^ 2 := by dsimp only [ρ']; linarith
  let ε : ℝ := R₀ ^ 2 / (4 * ρ') - 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]; rw [sub_pos, one_lt_div (by positivity)]; exact h4ρ'_lt
  have hprod_eq : 4 * ((1 + ε) * ρ') = R₀ ^ 2 := by dsimp only [ε]; field_simp; ring
  have hsmall_ev : ∀ᶠ N : ℕ in atTop,
      1 ≤ N ∧ c₃ / (N : ℝ) ≤ ρ' - ρ ∧
      let kN := Nat.ceil (((D + 1 : ℝ) * Real.log (N : ℝ)) / (2 * Real.log (R / R₀))) + 1
      8 * (kN : ℝ) ^ 3 * c₂ / (N : ℝ) ≤ ε * ρ' := by
    have h1 : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
    have h2 : ∀ᶠ N : ℕ in atTop, c₃ / (N : ℝ) ≤ ρ' - ρ :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
        (Iic_mem_nhds (by linarith))
    have h3 : ∀ᶠ N : ℕ in atTop,
        8 * ((Nat.ceil (((D + 1 : ℝ) * Real.log (N : ℝ)) /
          (2 * Real.log (R / R₀))) + 1 : ℕ) : ℝ) ^ 3 * c₂ / (N : ℝ) ≤ ε * ρ' := by
      let C : ℝ := ((D + 1 : ℝ) / (2 * Real.log (R / R₀)))
      have hC_nn : 0 ≤ C := by positivity
      have hlog_pow : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) * 6 := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos (1 / 6 : ℝ))
        rw [Real.log_rpow hNpos] at h; linarith
      have ht_zero : Tendsto
          (fun N : ℕ ↦ 8 * ((6 * C + 2) * (N : ℝ) ^ (1 / 6 : ℝ)) ^ 3 * c₂ / (N : ℝ))
          atTop (𝓝 0) := by
        have hrew : ∀ᶠ N : ℕ in atTop,
            (8 * (6 * C + 2) ^ 3 * c₂) / Real.sqrt (N : ℝ) =
              8 * ((6 * C + 2) * (N : ℝ) ^ (1 / 6 : ℝ)) ^ 3 * c₂ / (N : ℝ) := by
          filter_upwards [eventually_ge_atTop 1] with N hN
          have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 6 : ℝ)) 3, ← Real.rpow_mul hNnn,
            show (1 / 6 : ℝ) * (3 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
          have hsq : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
          field_simp [hsq]; rw [Real.sq_sqrt hNnn]
        exact Tendsto.congr' hrew (tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
      filter_upwards [eventually_ge_atTop 1, hlog_pow,
        ht_zero.eventually (Iic_mem_nhds (mul_pos hε_pos hρ'_pos))] with N hN hlp hlt
      have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hrpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) := Real.one_le_rpow hNge1 (by norm_num)
      have hk_le : ((Nat.ceil (((D + 1 : ℝ) * Real.log (N : ℝ)) /
            (2 * Real.log (R / R₀))) + 1 : ℕ) : ℝ) ≤
          (6 * C + 2) * (N : ℝ) ^ (1 / 6 : ℝ) := by
        have harg_nn : 0 ≤ ((D + 1 : ℝ) * Real.log (N : ℝ)) / (2 * Real.log (R / R₀)) :=
          div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hNge1)) (by positivity)
        have hceil := (Nat.ceil_lt_add_one harg_nn).le
        have hrewrite : ((D + 1 : ℝ) * Real.log (N : ℝ)) / (2 * Real.log (R / R₀)) =
            C * Real.log (N : ℝ) := by dsimp only [C]; ring
        push_cast; rw [hrewrite] at hceil ⊢
        calc (Nat.ceil (C * Real.log (N : ℝ)) : ℝ) + 1
            ≤ C * Real.log (N : ℝ) + 2 := by linarith
          _ ≤ C * ((N : ℝ) ^ (1 / 6 : ℝ) * 6) + 2 * (N : ℝ) ^ (1 / 6 : ℝ) := by nlinarith
          _ = (6 * C + 2) * (N : ℝ) ^ (1 / 6 : ℝ) := by ring
      calc 8 * ((Nat.ceil (((D + 1 : ℝ) * Real.log (N : ℝ)) /
              (2 * Real.log (R / R₀))) + 1 : ℕ) : ℝ) ^ 3 * c₂ / (N : ℝ)
          ≤ 8 * ((6 * C + 2) * (N : ℝ) ^ (1 / 6 : ℝ)) ^ 3 * c₂ / (N : ℝ) := by gcongr
        _ ≤ ε * ρ' := hlt
    exact h1.and (h2.and h3)
  filter_upwards [hsmall_ev] with N ⟨hN1, hc3_le, hsmall⟩
  let kN : ℕ := Nat.ceil (((D + 1 : ℝ) * Real.log (N : ℝ)) / (2 * Real.log (R / R₀))) + 1
  have hkN_pos : 0 < kN := Nat.succ_pos _
  have hrow' (i : Fin N) : ∑ j : Fin N, a N i j ≤ ρ' := (hrow N i).trans (by linarith)
  have hmom := integral_re_trace_pow_two_mul_gaussianProfileMatrix_le (hsym N) (hnn N) hrow'
    (hmax N) hρ'_pos.le hc₂ hε_pos.le hkN_pos hsmall
  have hmom2 : ∫ g, ((gaussianProfileMatrix (a N) g ^ (2 * kN)).trace).re
        ∂gaussianMatrixMeasure N ≤ (N : ℝ) * R₀ ^ (2 * kN) := by
    calc _ ≤ (N : ℝ) * (catalan kN : ℝ) * ((1 + ε) * ρ') ^ kN := hmom
      _ ≤ (N : ℝ) * 4 ^ kN * ((1 + ε) * ρ') ^ kN := by
          gcongr; exact_mod_cast Nat.catalan_le_four_pow kN
      _ = (N : ℝ) * (4 * ((1 + ε) * ρ')) ^ kN := by rw [mul_assoc, ← mul_pow]
      _ = (N : ℝ) * R₀ ^ (2 * kN) := by rw [hprod_eq, pow_mul]
  have htr_int : Integrable (fun g ↦ ((gaussianProfileMatrix (a N) g ^ (2 * kN)).trace).re)
      (gaussianMatrixMeasure N) := by
    have htr (g : Fin N × Fin N → ℝ) :
        (gaussianProfileMatrix (a N) g ^ (2 * kN)).trace =
          ∑ w : Fin (2 * kN) → Fin N,
            ∏ t : Fin (2 * kN), gaussianProfileMatrix (a N) g (w t) (w (finRotate (2 * kN) t)) :=
      Matrix.trace_pow_eq_sum_prod (gaussianProfileMatrix (a N) g) (by omega)
    have hintC : Integrable (fun g ↦ (gaussianProfileMatrix (a N) g ^ (2 * kN)).trace)
        (gaussianMatrixMeasure N) := by
      simp_rw [htr]
      exact integrable_finsetSum Finset.univ fun w _ ↦
        integrable_prod_gaussianProfileMatrix (a N) Finset.univ w (w ∘ finRotate (2 * kN))
    exact Complex.reCLM.integrable_comp hintC
  have hR_pos : 0 < R := hR₀_pos.trans hR_gt
  have hmeas_le : gaussianMatrixMeasure N {g | R < ‖gaussianProfileMatrix (a N) g‖} ≤
      ENNReal.ofReal ((N : ℝ) * (R₀ / R) ^ (2 * kN)) := by
    calc gaussianMatrixMeasure N {g | R < ‖gaussianProfileMatrix (a N) g‖}
        ≤ gaussianMatrixMeasure N {g | R ≤ ‖gaussianProfileMatrix (a N) g‖} :=
          measure_mono fun _ (hg : R < _) ↦ show R ≤ _ from le_of_lt hg
      _ ≤ ENNReal.ofReal
            ((∫ g, ((gaussianProfileMatrix (a N) g ^ (2 * kN)).trace).re
              ∂gaussianMatrixMeasure N) / R ^ (2 * kN)) :=
          TauCeti.Probability.meas_l2_opNorm_ge_le_integral_re_trace_pow_two_mul_div_pow
            (ae_of_all _ fun g ↦ isHermitian_gaussianProfileMatrix (a N) g) kN htr_int hR_pos
      _ ≤ ENNReal.ofReal ((N : ℝ) * (R₀ / R) ^ (2 * kN)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [div_pow, mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos hR_pos _)]
          exact hmom2
  refine hmeas_le.trans (ENNReal.ofReal_le_ofReal ?_)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hlog_bd : (D + 1 : ℝ) * Real.log (N : ℝ) ≤ (2 * kN : ℕ) * Real.log (R / R₀) := by
    have hk_ge : ((D + 1 : ℝ) * Real.log (N : ℝ)) / (2 * Real.log (R / R₀)) ≤ (kN : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [kN]; push_cast; linarith)
    have := (div_le_iff₀ (by positivity : 0 < 2 * Real.log (R / R₀))).mp hk_ge
    push_cast; linarith
  have hexp : (N : ℝ) ^ (D + 1) ≤ (R / R₀) ^ (2 * kN) := by
    rw [← Real.exp_log (pow_pos hNpos (D + 1)),
      ← Real.exp_log (pow_pos (by positivity : 0 < R / R₀) (2 * kN)),
      Real.log_pow, Real.log_pow]
    apply Real.exp_le_exp.mpr
    push_cast at hlog_bd ⊢; linarith
  have hinv_pow : (R₀ / R) ^ (2 * kN) ≤ ((N : ℝ) ^ (D + 1))⁻¹ := by
    rw [show R₀ / R = (R / R₀)⁻¹ by rw [inv_div], inv_pow]
    exact inv_anti₀ (pow_pos hNpos (D + 1)) hexp
  calc (N : ℝ) * (R₀ / R) ^ (2 * kN)
      ≤ (N : ℝ) * ((N : ℝ) ^ (D + 1))⁻¹ := mul_le_mul_of_nonneg_left hinv_pow hNpos.le
    _ = (N : ℝ)⁻¹ ^ D := by
        rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul, inv_pow]

/-- **Macroscopic operator-norm convergence in probability** `P(2 √ρ + δ < ‖A_N‖) → 0`. -/
theorem tendsto_measure_opNorm_gt_gaussianProfileMatrix
    {ρ c₂ c₃ δ : ℝ} (hρ : 0 < ρ) (hc₂ : 0 ≤ c₂) (hδ : 0 < δ)
    (a : (N : ℕ) → Fin N → Fin N → ℝ)
    (hsym : ∀ N u v, a N u v = a N v u) (hnn : ∀ N u v, 0 ≤ a N u v)
    (hrow : ∀ N i, ∑ j : Fin N, a N i j ≤ ρ + c₃ / (N : ℝ))
    (hmax : ∀ N i j, a N i j ≤ c₂ / (N : ℝ)) :
    Tendsto (fun N ↦ gaussianMatrixMeasure N
      {g | 2 * Real.sqrt ρ + δ < ‖gaussianProfileMatrix (a N) g‖}) atTop (𝓝 0) := by
  have h1 := measure_opNorm_gt_le_inv_pow_gaussianProfileMatrix hρ hc₂ hδ a hsym hnn hrow hmax 1
  have ht0 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((N : ℝ)⁻¹ ^ 1)) atTop (𝓝 0) := by
    have hr : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ ^ 1) atTop (𝓝 0) := by
      simpa only [pow_one, Function.comp_def] using
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hr
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using hcomp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0
    (Eventually.of_forall fun _ ↦ bot_le) h1

end MacroscopicOpNorm

end ProbabilityTheory
