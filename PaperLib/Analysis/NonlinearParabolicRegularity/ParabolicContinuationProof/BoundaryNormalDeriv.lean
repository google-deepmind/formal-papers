module

public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.BoundaryNormalCanon
public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.BdryTanBoot
public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.IntSpBoot

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.PDE.Parabolic.Holder.Restriction

/-!
# Normal-Derivative All-Order Boundary Bootstrap on Half-Balls

Upgrades the tangential-temporal hierarchy `W_tan` from `BdryTanBoot` to all
mixed space-time partial derivatives `(L, k)` (`L : List (Fin n)`, `k : ℕ`, including arbitrary
normal derivatives along `lastIdx hn`) extending continuously up to the boundary `{y_{n-1} = 0}`
and initial time `t = 0` on `(ball 0 r_fin ∩ {y | 0 ≤ y (lastIdx hn)}) × [0, τ_fin)`.

## Main declarations

* `TauCeti.PDE.boundary_all_partial_derivs_halfBall`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction
open PaperLib.Analysis.PDE (matrixPartialDeriv_fderiv_eq)
open PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof
  (boundary_tangential_bootstrap evalTangLowerGrid evalTangLowerGrid_apply
    tangential_lowerPDEForcing_eq_on_halfBall)

/-! ### Section 1: Normal-derivative induction and all-order half-ball bootstrap -/

section BoundaryNormalBootstrap

variable {n : ℕ}

private lemma perm_replicate_count_append_filter {α : Type*} [DecidableEq α] (x : α)
    (M : List α) : (List.replicate (M.count x) x ++ M.filter (· ≠ x)).Perm M := by
  induction M with
  | nil => simp
  | cons a M ih =>
    by_cases ha : a = x
    · subst ha
      simp only [List.count_cons_self, List.filter_cons, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, ↓reduceIte, List.replicate_succ, List.cons_append]
      exact ih.cons a
    · rw [List.count_cons_of_ne ha]
      simp only [List.filter_cons, ne_eq, ha, not_false_eq_true, decide_true, ↓reduceIte]
      exact List.perm_middle.trans (ih.cons a)

private lemma nbdCount_rep (hn : 0 < n) (s : ℕ) {M : List (Fin n)}
    (hM : ∀ q ∈ M, q ≠ lastIdx hn) :
    (List.replicate s (lastIdx hn) ++ M).count (lastIdx hn) = s := by
  simp [List.count_append, List.count_eq_zero.mpr (fun hmem ↦ hM _ hmem rfl)]

private lemma nbdFilter_rep (hn : 0 < n) (s : ℕ) {M : List (Fin n)}
    (hM : ∀ q ∈ M, q ≠ lastIdx hn) :
    (List.replicate s (lastIdx hn) ++ M).filter (· ≠ lastIdx hn) = M := by
  rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun a ha ↦ by
    simp [(List.mem_replicate.mp ha).2]), List.nil_append,
    List.filter_eq_self.mpr (fun a ha ↦ by simp [hM a ha])]

private lemma nbdCount_cons (hn : 0 < n) (a : Fin n) (S : List (Fin n)) :
    (a :: S).count (lastIdx hn) =
      S.count (lastIdx hn) + if a = lastIdx hn then 1 else 0 := by
  by_cases ha : a = lastIdx hn
  · simp [ha]
  · simp [ha]

private lemma nbdFilter_cons (hn : 0 < n) (a : Fin n) (S : List (Fin n)) :
    ((a :: S).filter (· ≠ lastIdx hn)).length =
      (S.filter (· ≠ lastIdx hn)).length + if a = lastIdx hn then 0 else 1 := by
  by_cases ha : a = lastIdx hn
  · subst ha; simp
  · simp [ha]

private lemma continuousOn_nbdPhiStep {E_in : Type*} [NormedAddCommGroup E_in]
    [NormedSpace ℝ E_in] {H_op : E_in → ℝ} (hH : ContDiff ℝ ∞ H_op) (m : ℕ)
    {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {Y : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → E_in}
    (hY : ∀ j : Fin m, ContinuousOn (uncurry (Y j.val)) S) :
    ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ΦStep H_op m (fun j : Fin m ↦ Y j.val z.1 z.2)) S :=
  (contDiff_ΦStep hH m).continuous.comp_continuousOn (continuousOn_pi.mpr hY)

private def nbdJet4TruncAt (hn : 0 < n)
    (getPrev : List (Fin n) → ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (M : List (Fin n)) (j s : ℕ) (maskLast : Bool)
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) : BootJet4 n :=
  let S := List.replicate s (lastIdx hn) ++ M
  (getPrev S j y t,
    ∑ i : Fin n, getPrev (i :: S) j y t • EuclideanSpace.single i (1 : ℝ),
    Matrix.of fun a b ↦
      if maskLast ∧ a = lastIdx hn ∧ b = lastIdx hn then 0
      else getPrev (b :: a :: S) j y t)

private def nbdCanonJet4 (hn : 0 < n) (u_raw : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (M : List (Fin n)) (j s : ℕ) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) : BootJet4 n :=
  let S := List.replicate s (lastIdx hn) ++ M
  (canonPartial u_raw S j y t,
    ∑ i : Fin n, canonPartial u_raw (i :: S) j y t • EuclideanSpace.single i (1 : ℝ),
    Matrix.of fun a b ↦ canonPartial u_raw (b :: a :: S) j y t)

private lemma nbdJet4Trunc_cont (hn : 0 < n) {r_fin τ_fin : ℝ}
    {r k d : ℕ} {L : List (Fin n)}
    (getPrev : List (Fin n) → ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hgetPrev_cont : ∀ M j,
      (M.count (lastIdx hn) < r + 3 ∨
        (M.count (lastIdx hn) = r + 3 ∧ j < k) ∨
        (M.count (lastIdx hn) = r + 3 ∧ j = k ∧
          (M.filter (· ≠ lastIdx hn)).length < d)) →
      ContinuousOn (uncurry (getPrev M j))
        ((ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 ≤ y (lastIdx hn)}) ×ˢ
          Ico (0 : ℝ) τ_fin))
    (M : List (Fin n)) (hM : ∀ q ∈ M, q ≠ lastIdx hn) (j s : ℕ) (maskLast : Bool)
    (hcond : (s + 2 < r + 3) ∨ (s ≤ r + 1 ∧ j < k) ∨
      (s ≤ r + 1 ∧ j = k ∧ M.length < d) ∨
      (s = r + 1 ∧ j = k ∧ M = L ∧ maskLast = true)) :
    ContinuousOn (uncurry (nbdJet4TruncAt hn getPrev M j s maskLast))
      ((ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 ≤ y (lastIdx hn)}) ×ˢ
        Ico (0 : ℝ) τ_fin) := by
  let S_hb : Set (EuclideanSpace ℝ (Fin n)) :=
    ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 ≤ y (lastIdx hn)}
  have hS_ord : ∀ S' : List (Fin n),
      (S'.count (lastIdx hn) ≤ s + 2 ∧
        (s + 2 < r + 3 ∨
          (S'.count (lastIdx hn) ≤ r + 3 ∧ j < k) ∨
          (S'.count (lastIdx hn) ≤ r + 3 ∧ j = k ∧
            (S'.filter (· ≠ lastIdx hn)).length ≤ M.length ∧ M.length < d) ∨
          (S'.count (lastIdx hn) < r + 3))) →
      ContinuousOn (uncurry (getPrev S' j)) (S_hb ×ˢ Ico (0 : ℝ) τ_fin) := by
    intro S' ⟨_, hdisj⟩
    refine hgetPrev_cont S' j ?_
    rcases hdisj with h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b, h3c, h3d⟩ | h4
    · left; omega
    · rcases lt_or_eq_of_le h2a with hlt | heq
      · left; exact hlt
      · right; left; exact ⟨heq, h2b⟩
    · rcases lt_or_eq_of_le h3a with hlt | heq
      · left; exact hlt
      · right; right; exact ⟨heq, h3b, Nat.lt_of_le_of_lt h3c h3d⟩
    · left; exact h4
  let S := List.replicate s (lastIdx hn) ++ M
  have hSc : S.count (lastIdx hn) = s := nbdCount_rep hn s hM
  have hSf : (S.filter (· ≠ lastIdx hn)).length = M.length := by rw [nbdFilter_rep hn s hM]
  dsimp only [uncurry, nbdJet4TruncAt]
  refine continuousOn_jet4_from_parts
    (f₀ := fun y t ↦ getPrev S j y t)
    (f₁ := fun i y t ↦ getPrev (i :: S) j y t)
    (f₂ := fun a b y t ↦
      if maskLast ∧ a = lastIdx hn ∧ b = lastIdx hn then 0
      else getPrev (b :: a :: S) j y t) ?_ ?_ ?_
  · refine hS_ord S ⟨by omega, ?_⟩
    rcases hcond with h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b, h3c⟩ | ⟨rfl, rfl, _, _⟩
    · left; exact h1
    · right; left; exact ⟨by omega, h2b⟩
    · right; right; left; exact ⟨by omega, h3b, hSf.le, h3c⟩
    · right; right; right; omega
  · intro i
    refine hS_ord (i :: S) ⟨by rw [nbdCount_cons, hSc]; split_ifs <;> omega, ?_⟩
    rcases hcond with h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b, h3c⟩ | ⟨rfl, rfl, _, _⟩
    · left; exact h1
    · right; left; exact ⟨by rw [nbdCount_cons, hSc]; split_ifs <;> omega, h2b⟩
    · by_cases hi : i = lastIdx hn
      · right; right; right; simp [hSc, hi]; omega
      · right; right; right; simp [hSc, hi]; omega
    · right; right; right; rw [nbdCount_cons, hSc]; split_ifs <;> omega
  · intro a b
    by_cases hmask : maskLast ∧ a = lastIdx hn ∧ b = lastIdx hn
    · have hzero : uncurry (fun y t ↦
          if maskLast = true ∧ a = lastIdx hn ∧ b = lastIdx hn then (0 : ℝ)
          else getPrev (b :: a :: S) j y t) = fun _ ↦ (0 : ℝ) := by
        ext ⟨y, t⟩; simp [hmask]
      rw [hzero]; exact continuousOn_const
    · have helse : uncurry (fun y t ↦
          if maskLast = true ∧ a = lastIdx hn ∧ b = lastIdx hn then (0 : ℝ)
          else getPrev (b :: a :: S) j y t) =
          uncurry (getPrev (b :: a :: S) j) := by
        ext ⟨y, t⟩; simp [hmask]
      rw [helse]
      have hcb : (b :: a :: S).count (lastIdx hn) =
          s + (if a = lastIdx hn then 1 else 0) + (if b = lastIdx hn then 1 else 0) := by
        rw [nbdCount_cons, nbdCount_cons, hSc]
      refine hS_ord (b :: a :: S) ⟨by split_ifs at hcb <;> omega, ?_⟩
      rcases hcond with h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b, h3c⟩ | ⟨rfl, rfl, _, hm_eq⟩
      · left; exact h1
      · right; left; exact ⟨by split_ifs at hcb <;> omega, h2b⟩
      · by_cases hab : a = lastIdx hn ∧ b = lastIdx hn
        · have hfab : ((b :: a :: S).filter (· ≠ lastIdx hn)).length = M.length := by
            rw [nbdFilter_cons, nbdFilter_cons, hSf]; simp [hab.1, hab.2]
          right; right; left
          exact ⟨by rw [hcb]; simp [hab.1, hab.2]; omega, h3b, hfab.le, h3c⟩
        · right; right; right
          rcases not_and_or.mp hab with ha | hb
          · simp [hcb, ha]; split_ifs <;> omega
          · simp [hcb, hb]; split_ifs <;> omega
      · subst hm_eq
        have hab : ¬ (a = lastIdx hn ∧ b = lastIdx hn) := fun h ↦ hmask ⟨rfl, h⟩
        right; right; right
        rcases not_and_or.mp hab with ha | hb
        · simp [hcb, ha]; split_ifs <;> omega
        · simp [hcb, hb]; split_ifs <;> omega

private lemma nbdCanonJet4_deriv (hn : 0 < n) {U_int : Set (EuclideanSpace ℝ (Fin n))}
    {τ_fin : ℝ} {u_raw : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hO_open : IsOpen (U_int ×ˢ Ioo 0 τ_fin))
    (hu_cd : ContDiffOn ℝ ∞ (uncurry u_raw) (U_int ×ˢ Ioo 0 τ_fin))
    (M : List (Fin n)) (j s : ℕ) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hyt : (y, t) ∈ U_int ×ˢ Ioo 0 τ_fin) :
    HasDerivAt (fun θ : ℝ ↦
        nbdCanonJet4 hn u_raw M j s (y + θ • EuclideanSpace.single (lastIdx hn) 1) t)
      (nbdCanonJet4 hn u_raw M j (s + 1) y t) 0 := by
  let e_last : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (lastIdx hn) 1
  let S := List.replicate s (lastIdx hn) ++ M
  let S' := List.replicate (s + 1) (lastIdx hn) ++ M
  have hS'_eq : S' = lastIdx hn :: S := rfl
  have hd0 : HasDerivAt (fun θ : ℝ ↦ canonPartial u_raw S j (y + θ • e_last) t)
      (canonPartial u_raw S' j y t) 0 := by
    rw [hS'_eq]
    exact hasDerivAt_canonPartial_space hO_open hu_cd S j (lastIdx hn) hyt
  have hd1 : HasDerivAt
      (fun θ : ℝ ↦ ∑ i : Fin n,
        canonPartial u_raw (i :: S) j (y + θ • e_last) t •
          EuclideanSpace.single i (1 : ℝ))
      (∑ i : Fin n, canonPartial u_raw (i :: S') j y t •
        EuclideanSpace.single i (1 : ℝ)) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hdi := hasDerivAt_canonPartial_space hO_open hu_cd (i :: S) j (lastIdx hn) hyt
    have hperm : (lastIdx hn :: i :: S).Perm (i :: S') := by
      rw [hS'_eq]; exact List.Perm.swap i (lastIdx hn) S
    have heq := canonPartial_perm hO_open hu_cd hperm j (y, t) hyt
    rw [heq] at hdi
    simpa using hdi.smul_const (EuclideanSpace.single i (1 : ℝ))
  have hd2 : HasDerivAt
      (fun θ : ℝ ↦ Matrix.of fun a b ↦
        canonPartial u_raw (b :: a :: S) j (y + θ • e_last) t)
      (Matrix.of fun a b ↦ canonPartial u_raw (b :: a :: S') j y t) 0 := by
    let ofL : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      { toFun := Matrix.of
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_pi fun a ↦ continuous_pi fun b ↦
          (continuous_apply b).comp (continuous_apply a) }
    have hpi : HasDerivAt (fun θ : ℝ ↦ fun a b ↦
          canonPartial u_raw (b :: a :: S) j (y + θ • e_last) t)
        (fun a b ↦ canonPartial u_raw (b :: a :: S') j y t) 0 := by
      refine hasDerivAt_pi.mpr fun a ↦ hasDerivAt_pi.mpr fun b ↦ ?_
      have hdi := hasDerivAt_canonPartial_space hO_open hu_cd (b :: a :: S) j
        (lastIdx hn) hyt
      have hperm : (lastIdx hn :: b :: a :: S).Perm (b :: a :: S') := by
        rw [hS'_eq]
        exact (List.Perm.swap b (lastIdx hn) (a :: S)).trans
          (List.Perm.cons b (List.Perm.swap a (lastIdx hn) S))
      have heq := canonPartial_perm hO_open hu_cd hperm j (y, t) hyt
      rwa [heq] at hdi
    exact ofL.hasFDerivAt.comp_hasDerivAt 0 hpi
  exact hd0.prodMk (hd1.prodMk hd2)

private lemma nbdJet4Trunc_eq (hn : 0 < n) {r_fin τ_fin : ℝ}
    {u_raw : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {r k d : ℕ} {L : List (Fin n)}
    (getPrev : List (Fin n) → ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hgetPrev_eq : ∀ M j,
      (M.count (lastIdx hn) < r + 3 ∨
        (M.count (lastIdx hn) = r + 3 ∧ j < k) ∨
        (M.count (lastIdx hn) = r + 3 ∧ j = k ∧
          (M.filter (· ≠ lastIdx hn)).length < d)) →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)},
      ∀ t ∈ Ioo (0 : ℝ) τ_fin, getPrev M j y t = canonPartial u_raw M j y t)
    (M : List (Fin n)) (hM : ∀ q ∈ M, q ≠ lastIdx hn) (j s : ℕ) (maskLast : Bool)
    (hcond : (s + 2 < r + 3) ∨ (s ≤ r + 1 ∧ j < k) ∨
      (s ≤ r + 1 ∧ j = k ∧ M.length < d) ∨
      (s = r + 1 ∧ j = k ∧ M = L ∧ maskLast = true))
    (y : EuclideanSpace ℝ (Fin n))
    (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)})
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) τ_fin) :
    nbdCanonJet4 hn u_raw M j s y t = nbdJet4TruncAt hn getPrev M j s maskLast y t +
      (if maskLast then
        (0, 0, Matrix.single (lastIdx hn) (lastIdx hn)
          (canonPartial u_raw (List.replicate (s + 2) (lastIdx hn) ++ M) j y t))
      else 0) := by
  let S := List.replicate s (lastIdx hn) ++ M
  have hSc : S.count (lastIdx hn) = s := nbdCount_rep hn s hM
  have hSf : (S.filter (· ≠ lastIdx hn)).length = M.length := by rw [nbdFilter_rep hn s hM]
  have hS_eq : ∀ S' : List (Fin n),
      (S'.count (lastIdx hn) ≤ s + 2 ∧
        (s + 2 < r + 3 ∨
          (S'.count (lastIdx hn) ≤ r + 3 ∧ j < k) ∨
          (S'.count (lastIdx hn) ≤ r + 3 ∧ j = k ∧
            (S'.filter (· ≠ lastIdx hn)).length ≤ M.length ∧ M.length < d) ∨
          (S'.count (lastIdx hn) < r + 3))) →
      getPrev S' j y t = canonPartial u_raw S' j y t := by
    intro S' ⟨_, hdisj⟩
    refine hgetPrev_eq S' j ?_ y hy t ht
    rcases hdisj with h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b, h3c, h3d⟩ | h4
    · left; omega
    · rcases lt_or_eq_of_le h2a with hlt | heq
      · left; exact hlt
      · right; left; exact ⟨heq, h2b⟩
    · rcases lt_or_eq_of_le h3a with hlt | heq
      · left; exact hlt
      · right; right; exact ⟨heq, h3b, Nat.lt_of_le_of_lt h3c h3d⟩
    · left; exact h4
  have h0 : getPrev S j y t = canonPartial u_raw S j y t := by
    refine hS_eq S ⟨by omega, ?_⟩
    rcases hcond with h1 | ⟨_, h2b⟩ | ⟨_, h3b, h3c⟩ | ⟨rfl, rfl, _, _⟩
    · left; exact h1
    · right; left; exact ⟨by omega, h2b⟩
    · right; right; left; exact ⟨by omega, h3b, hSf.le, h3c⟩
    · right; right; right; omega
  have h1 : ∀ i, getPrev (i :: S) j y t = canonPartial u_raw (i :: S) j y t := fun i ↦ by
    refine hS_eq (i :: S) ⟨by rw [nbdCount_cons, hSc]; split_ifs <;> omega, ?_⟩
    rcases hcond with h1 | ⟨_, h2b⟩ | ⟨_, h3b, h3c⟩ | ⟨rfl, rfl, _, _⟩
    · left; exact h1
    · right; left; exact ⟨by rw [nbdCount_cons, hSc]; split_ifs <;> omega, h2b⟩
    · by_cases hi : i = lastIdx hn
      · right; right; right; simp [hSc, hi]; omega
      · right; right; right; simp [hSc, hi]; omega
    · right; right; right; rw [nbdCount_cons, hSc]; split_ifs <;> omega
  apply Prod.ext
  · cases maskLast <;> simp [nbdCanonJet4, nbdJet4TruncAt, h0, S]
  · apply Prod.ext
    · cases maskLast <;> simp [nbdCanonJet4, nbdJet4TruncAt, h1, S]
    · ext a b
      by_cases hmask : maskLast ∧ a = lastIdx hn ∧ b = lastIdx hn
      · rcases hmask with ⟨rfl, rfl, rfl⟩
        simp [nbdCanonJet4, nbdJet4TruncAt, List.replicate_succ]
      · have h2 : getPrev (b :: a :: S) j y t = canonPartial u_raw (b :: a :: S) j y t := by
          have hcb : (b :: a :: S).count (lastIdx hn) =
              s + (if a = lastIdx hn then 1 else 0) + (if b = lastIdx hn then 1 else 0) := by
            rw [nbdCount_cons, nbdCount_cons, hSc]
          refine hS_eq (b :: a :: S) ⟨by split_ifs at hcb <;> omega, ?_⟩
          rcases hcond with h1' | ⟨_, h2b⟩ | ⟨_, h3b, h3c⟩ | ⟨rfl, rfl, _, hm_eq⟩
          · left; exact h1'
          · right; left; exact ⟨by split_ifs at hcb <;> omega, h2b⟩
          · by_cases hab : a = lastIdx hn ∧ b = lastIdx hn
            · have hfab : ((b :: a :: S).filter (· ≠ lastIdx hn)).length = M.length := by
                rw [nbdFilter_cons, nbdFilter_cons, hSf]; simp [hab.1, hab.2]
              right; right; left
              exact ⟨by rw [hcb]; simp [hab.1, hab.2]; omega, h3b, hfab.le, h3c⟩
            · right; right; right
              rcases not_and_or.mp hab with ha | hb
              · simp [hcb, ha]; split_ifs <;> omega
              · simp [hcb, hb]; split_ifs <;> omega
          · subst hm_eq
            have hab : ¬ (a = lastIdx hn ∧ b = lastIdx hn) := fun h ↦ hmask ⟨rfl, h⟩
            right; right; right
            rcases not_and_or.mp hab with ha | hb
            · simp [hcb, ha]; split_ifs <;> omega
            · simp [hcb, hb]; split_ifs <;> omega
        cases maskLast
        · simp [nbdCanonJet4, nbdJet4TruncAt, h2, S]
        · have hab : ¬ (a = lastIdx hn ∧ b = lastIdx hn) := fun h ↦ hmask ⟨rfl, h⟩
          dsimp only [nbdCanonJet4, nbdJet4TruncAt]
          by_cases ha : a = lastIdx hn <;> by_cases hb : b = lastIdx hn
          · exact absurd ⟨ha, hb⟩ hab
          · simpa [ha, hb, Ne.symm hb] using h2.symm
          · simpa [ha, Ne.symm ha] using h2.symm
          · simpa [ha, Ne.symm ha] using h2.symm

private lemma nbdBoot_deriv_dir (hn : 0 < n) {U_int : Set (EuclideanSpace ℝ (Fin n))}
    {τ_fin : ℝ} {u_raw : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hO_open : IsOpen (U_int ×ˢ Ioo 0 τ_fin))
    (hu_cd : ContDiffOn ℝ ∞ (uncurry u_raw) (U_int ×ˢ Ioo 0 τ_fin))
    (s : ℕ) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hyt : (y, t) ∈ U_int ×ˢ Ioo 0 τ_fin) :
    HasDerivAt (fun θ : ℝ ↦
        (((if s = 0 then y + θ • EuclideanSpace.single (lastIdx hn) 1
            else if s = 1 then EuclideanSpace.single (lastIdx hn) 1 else 0,
          nbdCanonJet4 hn u_raw [] 0 s
            (y + θ • EuclideanSpace.single (lastIdx hn) 1) t) : BootJetSpace n)))
      (if s + 1 = 0 then y
        else if s + 1 = 1 then EuclideanSpace.single (lastIdx hn) 1 else 0,
        nbdCanonJet4 hn u_raw [] 0 (s + 1) y t) 0 := by
  let e_last : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (lastIdx hn) 1
  have hx : HasDerivAt (fun θ : ℝ ↦
      if s = 0 then y + θ • e_last else if s = 1 then e_last else 0)
      (if s + 1 = 0 then y else if s + 1 = 1 then e_last else 0) 0 := by
    rcases s with _ | _ | s
    · simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e_last).const_add y
    · simpa using hasDerivAt_const (0 : ℝ) e_last
    · simpa using hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin n))
  exact hx.prodMk (nbdCanonJet4_deriv hn hO_open hu_cd [] 0 s y t hyt)

private lemma boundary_normal_m_le2 (hn : 0 < n) {r_fin τ_fin : ℝ}
    (hτ_fin : 0 < τ_fin)
    (hU_open : IsOpen (ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)}))
    (hO_open : IsOpen
      ((ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)}) ×ˢ Ioo 0 τ_fin))
    (W_tan : List (Fin n) → ℕ →
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_fin)
    (u_raw : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hu_cd : ContDiffOn ℝ ∞ (uncurry u_raw)
      ((ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)}) ×ˢ Ioo 0 τ_fin))
    (hW_tan_canon : ∀ L k, (∀ q ∈ L, q ≠ lastIdx hn) →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)},
      ∀ t (ht : t ∈ Ioo (0 : ℝ) τ_fin),
        W_tan L k (slabMk y ⟨t, Ioo_subset_Icc_self ht⟩) = canonPartial u_raw L k y t)
    {m : ℕ} (hm_le2 : m ≤ 2) (k : ℕ) (L : List (Fin n)) (hL_tan : ∀ q ∈ L, q ≠ lastIdx hn) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      ContinuousOn (uncurry w)
        ((ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 ≤ y (lastIdx hn)}) ×ˢ
          Ico (0 : ℝ) τ_fin) ∧
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)},
      ∀ t ∈ Ioo (0 : ℝ) τ_fin,
        w y t = canonPartial u_raw (List.replicate m (lastIdx hn) ++ L) k y t := by
  let e_last : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (lastIdx hn) 1
  interval_cases m
  · refine ⟨fun y t ↦ W_tan L k (slabMk y (projIcc 0 τ_fin hτ_fin.le t)), ?_, ?_⟩
    · dsimp only [uncurry]
      exact ((valueL (W_tan L k)).continuous.comp (continuous_slabMk.comp
        (continuous_fst.prodMk ((continuous_projIcc (h := hτ_fin.le)).comp
          continuous_snd)))).continuousOn
    · intro y hy t ht
      dsimp only
      rw [projIcc_of_mem hτ_fin.le (Ioo_subset_Icc_self ht), List.replicate_zero, List.nil_append]
      exact hW_tan_canon L k hL_tan y hy t ht
  · refine ⟨fun y t ↦
        spatialFDerivL (W_tan L k) (slabMk y (projIcc 0 τ_fin hτ_fin.le t)) e_last, ?_, ?_⟩
    · dsimp only [uncurry]
      exact ((ContinuousLinearMap.apply ℝ ℝ e_last).continuous.comp
        ((spatialFDerivL (W_tan L k)).continuous.comp (continuous_slabMk.comp
          (continuous_fst.prodMk ((continuous_projIcc (h := hτ_fin.le)).comp
            continuous_snd))))).continuousOn
    · intro y hy t ht
      dsimp only
      rw [projIcc_of_mem hτ_fin.le (Ioo_subset_Icc_self ht), List.replicate_one,
        List.singleton_append]
      have hfd0 : HasFDerivAt
          (fun z ↦ W_tan L k (slabMk z ⟨t, Ioo_subset_Icc_self ht⟩))
          (spatialFDerivL (W_tan L k) (slabMk y ⟨t, Ioo_subset_Icc_self ht⟩))
          (y + (0 : ℝ) • e_last) := by
        simpa only [zero_smul, add_zero] using
          (W_tan L k).hasSpatialFDerivAt ⟨t, Ioo_subset_Icc_self ht⟩ y
      have hline : HasDerivAt (fun θ : ℝ ↦ y + θ • e_last) e_last 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e_last).const_add y
      have hd1 : HasDerivAt
          (fun θ : ℝ ↦ W_tan L k (slabMk (y + θ • e_last) ⟨t, Ioo_subset_Icc_self ht⟩))
          (spatialFDerivL (W_tan L k) (slabMk y ⟨t, Ioo_subset_Icc_self ht⟩) e_last) 0 := by
        simpa [Function.comp_def] using hfd0.comp_hasDerivAt 0 hline
      have hcont : ContinuousAt (fun θ : ℝ ↦ y + θ • e_last) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have hev_θ : (fun θ : ℝ ↦ W_tan L k (slabMk (y + θ • e_last)
            ⟨t, Ioo_subset_Icc_self ht⟩)) =ᶠ[𝓝 0]
          fun θ : ℝ ↦ canonPartial u_raw L k (y + θ • e_last) t := by
        filter_upwards [hcont.preimage_mem_nhds (hU_open.mem_nhds (by simpa using hy))] with θ hθ
        exact hW_tan_canon L k hL_tan _ hθ t ht
      exact (hd1.congr_of_eventuallyEq hev_θ.symm).unique
        (hasDerivAt_canonPartial_space hO_open hu_cd L k (lastIdx hn) ⟨hy, ht⟩)
  · refine ⟨fun y t ↦
        spatialSecondFDerivL (W_tan L k) (slabMk y (projIcc 0 τ_fin hτ_fin.le t))
          e_last e_last, ?_, ?_⟩
    · dsimp only [uncurry]
      exact ((ContinuousLinearMap.apply ℝ ℝ e_last).continuous.comp
        ((ContinuousLinearMap.apply ℝ _ e_last).continuous.comp
          ((spatialSecondFDerivL (W_tan L k)).continuous.comp (continuous_slabMk.comp
            (continuous_fst.prodMk ((continuous_projIcc (h := hτ_fin.le)).comp
              continuous_snd)))))).continuousOn
    · intro y hy t ht
      dsimp only
      rw [projIcc_of_mem hτ_fin.le (Ioo_subset_Icc_self ht)]
      change spatialSecondFDerivL (W_tan L k) (slabMk y ⟨t, Ioo_subset_Icc_self ht⟩)
          e_last e_last =
        canonPartial u_raw (lastIdx hn :: lastIdx hn :: L) k y t
      have hjt := jet4_eq_canon_of_open hU_open le_rfl hu_cd L k
        (fun z hz s hs ↦ hW_tan_canon L k hL_tan z hz s hs) hy ht
      have hmat := congr_fun (congr_fun (congrArg (fun q : BootJet4 n ↦ q.2.2) hjt)
        (lastIdx hn)) (lastIdx hn)
      have hfd_w : fderiv ℝ (fun z ↦ W_tan L k (slabMk z ⟨t, Ioo_subset_Icc_self ht⟩)) =
          fun z ↦ spatialFDerivL (W_tan L k) (slabMk z ⟨t, Ioo_subset_Icc_self ht⟩) :=
        funext fun z ↦ ((W_tan L k).hasSpatialFDerivAt ⟨t, Ioo_subset_Icc_self ht⟩ z).fderiv
      dsimp only [jet4Of_apply] at hmat
      rw [hessianMatrix_apply, hfd_w,
        ((W_tan L k).hasSpatialSecondFDerivAt ⟨t, Ioo_subset_Icc_self ht⟩ y).fderiv,
        Matrix.of_apply] at hmat
      exact hmat

private lemma boundary_normal_base_case (hn : 0 < n)
    {F_ext : BootJetSpace n → ℝ} (hF_cd : ContDiff ℝ ∞ F_ext)
    {lam₁ r_fin τ_fin : ℝ} (hlam₁ : 0 < lam₁) (hτ_fin : 0 < τ_fin)
    (hU_open : IsOpen (ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)}))
    (hO_open : IsOpen
      ((ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)}) ×ˢ Ioo 0 τ_fin))
    (W_tan : List (Fin n) → ℕ →
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_fin)
    (u_raw : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hu_cd : ContDiffOn ℝ ∞ (uncurry u_raw)
      ((ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)}) ×ˢ Ioo 0 τ_fin))
    (hW_tan_canon : ∀ L k, (∀ q ∈ L, q ≠ lastIdx hn) →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)},
      ∀ t (ht : t ∈ Ioo (0 : ℝ) τ_fin),
        W_tan L k (slabMk y ⟨t, Ioo_subset_Icc_self ht⟩) = canonPartial u_raw L k y t)
    (hW_base_pde : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 ≤ y (lastIdx hn)},
      ∀ t : Icc (0 : ℝ) τ_fin, W_tan [] 1 (slabMk y t) = F_ext (bootJetOf (W_tan [] 0) y t))
    (A_last : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hA_cont : ContinuousOn (uncurry A_last)
      ((ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 ≤ y (lastIdx hn)}) ×ˢ
        Ico (0 : ℝ) τ_fin))
    (hA_pos : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 ≤ y (lastIdx hn)},
      ∀ t ∈ Ico (0 : ℝ) τ_fin, lam₁ ≤ A_last y t)
    (hA_eq : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)},
      ∀ t (ht : t ∈ Ioo (0 : ℝ) τ_fin),
        A_last y t = fderiv ℝ F_ext (bootJetOf (W_tan [] 0) y ⟨t, Ioo_subset_Icc_self ht⟩)
          (0, 0, 0, Matrix.single (lastIdx hn) (lastIdx hn) (1 : ℝ)))
    (r : ℕ)
    (getPrev : List (Fin n) → ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hgetPrev_cont : ∀ M j,
      (M.count (lastIdx hn) < r + 3 ∨
        (M.count (lastIdx hn) = r + 3 ∧ j < 0) ∨
        (M.count (lastIdx hn) = r + 3 ∧ j = 0 ∧
          (M.filter (· ≠ lastIdx hn)).length < 0)) →
      ContinuousOn (uncurry (getPrev M j))
        ((ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 ≤ y (lastIdx hn)}) ×ˢ
          Ico (0 : ℝ) τ_fin))
    (hgetPrev_eq : ∀ M j,
      (M.count (lastIdx hn) < r + 3 ∨
        (M.count (lastIdx hn) = r + 3 ∧ j < 0) ∨
        (M.count (lastIdx hn) = r + 3 ∧ j = 0 ∧
          (M.filter (· ≠ lastIdx hn)).length < 0)) →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)},
      ∀ t ∈ Ioo (0 : ℝ) τ_fin, getPrev M j y t = canonPartial u_raw M j y t) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      ContinuousOn (uncurry w)
        ((ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 ≤ y (lastIdx hn)}) ×ˢ
          Ico (0 : ℝ) τ_fin) ∧
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)},
      ∀ t ∈ Ioo (0 : ℝ) τ_fin,
        w y t = canonPartial u_raw (List.replicate (r + 3) (lastIdx hn) ++ []) 0 y t := by
  let e_last : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (lastIdx hn) 1
  let U_int := ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)}
  let S_hb := ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 ≤ y (lastIdx hn)}
  let B_trunc : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → BootJetSpace n := fun s y t ↦
    (if s = 0 then y else if s = 1 then e_last else 0,
      nbdJet4TruncAt hn getPrev [] 0 s (decide (s = r + 1)) y t)
  have hB_cont : ∀ s ≤ r + 1, ContinuousOn (uncurry (B_trunc s)) (S_hb ×ˢ Ico (0 : ℝ) τ_fin) := by
    intro s hs
    have hx_c : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
        if s = 0 then z.1 else if s = 1 then e_last else 0) (S_hb ×ˢ Ico (0 : ℝ) τ_fin) := by
      split_ifs <;> [exact continuousOn_fst; exact continuousOn_const; exact continuousOn_const]
    refine hx_c.prodMk (nbdJet4Trunc_cont hn (k := 0) (d := 0) (L := []) getPrev hgetPrev_cont
      [] (fun _ h ↦ by simp at h) 0 s _ ?_)
    by_cases hsr : s = r + 1
    · right; right; right; simp [hsr]
    · left; omega
  let w_num : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦
    getPrev (List.replicate (r + 1) (lastIdx hn)) 1 y t -
      fderiv ℝ F_ext (B_trunc 0 y t) (B_trunc (r + 1) y t) -
      ΦStep F_ext (r + 1) (fun j : Fin (r + 1) ↦ B_trunc j.val y t)
  refine ⟨fun y t ↦ w_num y t / A_last y t, ?_, ?_⟩
  · refine ContinuousOn.div ?_ hA_cont
      (fun z hz ↦ ne_of_gt (lt_of_lt_of_le hlam₁ (hA_pos z.1 hz.1 z.2 hz.2)))
    have h1 := hgetPrev_cont (List.replicate (r + 1) (lastIdx hn)) 1
      (by left; rw [List.count_replicate]; simp)
    have hfd_c : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
        fderiv ℝ F_ext (B_trunc 0 z.1 z.2) (B_trunc (r + 1) z.1 z.2))
        (S_hb ×ˢ Ico (0 : ℝ) τ_fin) :=
      (((hF_cd.fderiv_right (m := ∞) (by simp)).continuous.comp_continuousOn
        (hB_cont 0 (Nat.zero_le _))).clm_apply (hB_cont (r + 1) le_rfl))
    have hphi_c := continuousOn_nbdPhiStep hF_cd (r + 1) (S := S_hb ×ˢ Ico (0 : ℝ) τ_fin)
      (Y := B_trunc) (fun j ↦ hB_cont j.val (by omega))
    exact (h1.sub hfd_c).sub hphi_c
  · intro y hy t ht
    let Yc : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → BootJetSpace n := fun s x' t' ↦
      (if s = 0 then x' else if s = 1 then e_last else 0, nbdCanonJet4 hn u_raw [] 0 s x' t')
    have hid := iterated_singleDir_deriv_comp hF_cd hO_open Yc
      (fun j x' t' hxt' ↦ nbdBoot_deriv_dir hn hO_open hu_cd j x' t' hxt') (r + 1) (by omega)
      y t ⟨hy, ht⟩
    have hev_op : ∀ x' ∈ U_int, ∀ t' ∈ Ioo (0 : ℝ) τ_fin,
        F_ext (Yc 0 x' t') = canonPartial u_raw [] 1 x' t' := fun x' hx' t' ht' ↦ by
      have hj := jet4_eq_canon_of_open hU_open le_rfl hu_cd [] 0
        (fun z hz s hs ↦ hW_tan_canon [] 0 (fun _ h ↦ by simp at h) z hz s hs) hx' ht'
      have hb0 : Yc 0 x' t' = bootJetOf (W_tan [] 0) x' ⟨t', Ioo_subset_Icc_self ht'⟩ := by
        dsimp only [Yc, nbdCanonJet4]; rw [bootJetOf_apply, hj]; rfl
      have hx_mem : x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∧ 0 < x' (lastIdx hn) := hx'
      rw [hb0, ← hW_base_pde x' ⟨hx_mem.1, hx_mem.2.le⟩ ⟨t', Ioo_subset_Icc_self ht'⟩]
      exact hW_tan_canon [] 1 (fun _ h ↦ by simp at h) x' hx' t' ht'
    have h_lhs_eq : canonDirDeriv e_last (fun x' t' ↦ F_ext (Yc 0 x' t')) (r + 1) y t =
        getPrev (List.replicate (r + 1) (lastIdx hn)) 1 y t := by
      have hc_eq : ∀ s x' t', (x', t') ∈ U_int ×ˢ Ioo 0 τ_fin →
          canonDirDeriv e_last (fun a b ↦ F_ext (Yc 0 a b)) s x' t' =
            canonDirDeriv e_last (canonPartial u_raw [] 1) s x' t' := by
        intro s
        induction s with
        | zero => exact fun x' t' hxt' ↦ hev_op x' hxt'.1 t' hxt'.2
        | succ s ihs =>
          intro x' t' hxt'
          have hcont : ContinuousAt (fun θ : ℝ ↦ (x' + θ • e_last, t')) 0 :=
            (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).prodMk
              continuousAt_const
          have hev : (fun θ : ℝ ↦ canonDirDeriv e_last (fun a b ↦ F_ext (Yc 0 a b)) s
                (x' + θ • e_last) t') =ᶠ[𝓝 0]
              fun θ : ℝ ↦ canonDirDeriv e_last (canonPartial u_raw [] 1) s
                (x' + θ • e_last) t' := by
            filter_upwards [hcont.preimage_mem_nhds
              (hO_open.mem_nhds (by simpa [U_int, zero_smul, add_zero] using hxt'))] with θ hθ
            exact ihs _ _ hθ
          exact hev.deriv_eq
      rw [hc_eq (r + 1) y t ⟨hy, ht⟩,
        canonDirDeriv_canonPartial_eq hO_open hu_cd (lastIdx hn) [] 1 (r + 1) ⟨hy, ht⟩,
        List.append_nil]
      symm
      refine hgetPrev_eq _ 1 ?_ y hy t ht
      left; rw [List.count_replicate]; simp
    have hB_lt : ∀ j < r + 1, Yc j y t = B_trunc j y t := fun j hj ↦ by
      have he := nbdJet4Trunc_eq hn (k := 0) (d := 0) (L := []) getPrev hgetPrev_eq
        [] (fun _ h ↦ by simp at h) 0 j false (Or.inl (by omega)) y hy t ht
      simp [Yc, B_trunc, show j ≠ r + 1 by omega, he]
    have hB_top : Yc (r + 1) y t = B_trunc (r + 1) y t +
        (0, 0, 0, Matrix.single (lastIdx hn) (lastIdx hn)
          (canonPartial u_raw (List.replicate (r + 3) (lastIdx hn) ++ []) 0 y t)) := by
      have he := nbdJet4Trunc_eq hn (k := 0) (d := 0) (L := []) getPrev hgetPrev_eq
        [] (fun _ h ↦ by simp at h) 0 (r + 1) true
        (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))) y hy t ht
      simp only [↓reduceIte] at he
      apply Prod.ext
      · simp [Yc, B_trunc]
      · dsimp only [Yc, B_trunc]; simp only [Prod.snd_add]; exact he
    let dir0 : BootJetSpace n :=
      (0, 0, 0, Matrix.single (lastIdx hn) (lastIdx hn) (1 : ℝ))
    have hA_eq_b : fderiv ℝ F_ext (B_trunc 0 y t) dir0 = A_last y t := by
      have hj := jet4_eq_canon_of_open hU_open le_rfl hu_cd [] 0
        (fun z hz s hs ↦ hW_tan_canon [] 0 (fun _ h ↦ by simp at h) z hz s hs) hy ht
      have hb0 : B_trunc 0 y t = bootJetOf (W_tan [] 0) y ⟨t, Ioo_subset_Icc_self ht⟩ := by
        rw [← hB_lt 0 (Nat.succ_pos r)]
        dsimp only [Yc, nbdCanonJet4]
        rw [bootJetOf_apply, hj]
        rfl
      rw [hb0]; exact (hA_eq y hy t ht).symm
    rw [h_lhs_eq, hB_lt 0 (Nat.succ_pos r), hB_top, map_add] at hid
    have hphi_eq :
        (fun j : Fin (r + 1) ↦ Yc j.val y t) = fun j : Fin (r + 1) ↦ B_trunc j.val y t :=
      funext fun j ↦ hB_lt j.val j.isLt
    rw [hphi_eq] at hid
    have hsmul : ((0, 0, 0, Matrix.single (lastIdx hn) (lastIdx hn)
        (canonPartial u_raw (List.replicate (r + 3) (lastIdx hn) ++ []) 0 y t)) :
          BootJetSpace n) =
        canonPartial u_raw (List.replicate (r + 3) (lastIdx hn) ++ []) 0 y t • dir0 := by
      dsimp only [dir0]; ext <;> simp [Matrix.single_apply]
    have hterm : fderiv ℝ F_ext (B_trunc 0 y t)
        (0, 0, 0, Matrix.single (lastIdx hn) (lastIdx hn)
          (canonPartial u_raw (List.replicate (r + 3) (lastIdx hn) ++ []) 0 y t)) =
        canonPartial u_raw (List.replicate (r + 3) (lastIdx hn) ++ []) 0 y t * A_last y t := by
      rw [hsmul, map_smul, smul_eq_mul, hA_eq_b]
    have hA_ne : A_last y t ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le hlam₁
        (hA_pos y ⟨hy.1, show (0 : ℝ) ≤ y (lastIdx hn) from hy.2.le⟩ t (Ioo_subset_Ico_self ht)))
    have hid' : getPrev (List.replicate (r + 1) (lastIdx hn)) 1 y t =
        fderiv ℝ F_ext (B_trunc 0 y t) (B_trunc (r + 1) y t) +
          canonPartial u_raw (List.replicate (r + 3) (lastIdx hn) ++ []) 0 y t * A_last y t +
          ΦStep F_ext (r + 1) (fun j : Fin (r + 1) ↦ B_trunc j.val y t) :=
      Eq.trans hid (congrArg
        (· + ΦStep F_ext (r + 1) (fun j : Fin (r + 1) ↦ B_trunc j.val y t))
        (congrArg (fderiv ℝ F_ext (B_trunc 0 y t) (B_trunc (r + 1) y t) + ·) hterm))
    dsimp only [w_num]; rw [div_eq_iff hA_ne]; linarith [hid']

private lemma boundary_normal_ind_case (hn : 0 < n)
    {F_ext : BootJetSpace n → ℝ} (hF_cd : ContDiff ℝ ∞ F_ext)
    {lam₁ r_fin τ_fin : ℝ} (hlam₁ : 0 < lam₁) (hτ_fin : 0 < τ_fin)
    (hU_open : IsOpen (ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)}))
    (hO_open : IsOpen
      ((ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)}) ×ˢ Ioo 0 τ_fin))
    (W_tan : List (Fin n) → ℕ →
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_fin)
    (u_raw : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hu_cd : ContDiffOn ℝ ∞ (uncurry u_raw)
      ((ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)}) ×ˢ Ioo 0 τ_fin))
    (hW_tan_canon : ∀ L k, (∀ q ∈ L, q ≠ lastIdx hn) →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)},
      ∀ t (ht : t ∈ Ioo (0 : ℝ) τ_fin),
        W_tan L k (slabMk y ⟨t, Ioo_subset_Icc_self ht⟩) = canonPartial u_raw L k y t)
    (hW_tan_pde : ∀ L, (∀ q ∈ L, q ≠ lastIdx hn) → ∀ k, (hk : k = 0 → 0 < L.length) →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 ≤ y (lastIdx hn)},
      ∀ t : Icc (0 : ℝ) τ_fin,
        W_tan L (k + 1) (slabMk y t) =
          fderiv ℝ F_ext (bootJetOf (W_tan [] 0) y t) (0, jet4Of (W_tan L k) y t) +
          lowerPDEForcing F_ext k L hk (evalTangLowerGrid hn W_tan L.length k y t))
    (A_last : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hA_cont : ContinuousOn (uncurry A_last)
      ((ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 ≤ y (lastIdx hn)}) ×ˢ
        Ico (0 : ℝ) τ_fin))
    (hA_pos : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 ≤ y (lastIdx hn)},
      ∀ t ∈ Ico (0 : ℝ) τ_fin, lam₁ ≤ A_last y t)
    (hA_eq : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)},
      ∀ t (ht : t ∈ Ioo (0 : ℝ) τ_fin),
        A_last y t = fderiv ℝ F_ext (bootJetOf (W_tan [] 0) y ⟨t, Ioo_subset_Icc_self ht⟩)
          (0, 0, 0, Matrix.single (lastIdx hn) (lastIdx hn) (1 : ℝ)))
    {r k d : ℕ} {L : List (Fin n)} (hL_tan : ∀ q ∈ L, q ≠ lastIdx hn) (hd_eq : L.length = d)
    (hbase_case : ¬ (k = 0 ∧ d = 0))
    (getPrev : List (Fin n) → ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hgetPrev_cont : ∀ M j,
      (M.count (lastIdx hn) < r + 3 ∨
        (M.count (lastIdx hn) = r + 3 ∧ j < k) ∨
        (M.count (lastIdx hn) = r + 3 ∧ j = k ∧
          (M.filter (· ≠ lastIdx hn)).length < d)) →
      ContinuousOn (uncurry (getPrev M j))
        ((ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 ≤ y (lastIdx hn)}) ×ˢ
          Ico (0 : ℝ) τ_fin))
    (hgetPrev_eq : ∀ M j,
      (M.count (lastIdx hn) < r + 3 ∨
        (M.count (lastIdx hn) = r + 3 ∧ j < k) ∨
        (M.count (lastIdx hn) = r + 3 ∧ j = k ∧
          (M.filter (· ≠ lastIdx hn)).length < d)) →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)},
      ∀ t ∈ Ioo (0 : ℝ) τ_fin, getPrev M j y t = canonPartial u_raw M j y t) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      ContinuousOn (uncurry w)
        ((ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 ≤ y (lastIdx hn)}) ×ˢ
          Ico (0 : ℝ) τ_fin) ∧
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)},
      ∀ t ∈ Ioo (0 : ℝ) τ_fin,
        w y t = canonPartial u_raw (List.replicate (r + 3) (lastIdx hn) ++ L) k y t := by
  let e_last : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (lastIdx hn) 1
  let U_int := ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)}
  let S_hb := ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 ≤ y (lastIdx hn)}
  have hk_cond : k = 0 → 0 < L.length := fun hk0 ↦ by
    subst hk0; rw [hd_eq]; by_contra hle; apply hbase_case; exact ⟨rfl, by omega⟩
  let H_op : BootJetSpace n × BootJet4 n × LowerGrid n L.length k → ℝ := fun q ↦
    fderiv ℝ F_ext q.1 (0, q.2.1) + lowerPDEForcing F_ext k L hk_cond q.2.2
  have hH_cd : ContDiff ℝ ∞ H_op := by
    have h1 : ContDiff ℝ ∞
        (fun q : BootJetSpace n × BootJet4 n × LowerGrid n L.length k ↦
          fderiv ℝ F_ext q.1 (0, q.2.1)) :=
      ((hF_cd.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply
        (contDiff_const.prodMk (contDiff_fst.comp contDiff_snd))
    have h2 : ContDiff ℝ ∞
        (fun q : BootJetSpace n × BootJet4 n × LowerGrid n L.length k ↦
          lowerPDEForcing F_ext k L hk_cond q.2.2) :=
      (contDiff_lowerPDEForcing hF_cd k L hk_cond).comp (contDiff_snd.comp contDiff_snd)
    exact h1.add h2
  let bootSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → BootJetSpace n := fun s y t ↦
    (if s = 0 then y else if s = 1 then e_last else 0,
      nbdJet4TruncAt hn getPrev [] 0 s false y t)
  let gridSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → LowerGrid n L.length k := fun s y t ↦
    ((if s = 0 then y else if s = 1 then e_last else 0),
      fun l σ j ↦ if ∀ q : Fin l.val, σ q ≠ lastIdx hn then
        nbdJet4TruncAt hn getPrev (List.ofFn σ) j.val s false y t else 0,
      fun l σ ↦ if ∀ q : Fin l.val, σ q ≠ lastIdx hn then
        nbdJet4TruncAt hn getPrev (List.ofFn σ) k s false y t else 0)
  let Y_trunc : ℕ → EuclideanSpace ℝ (Fin n) → ℝ →
      BootJetSpace n × BootJet4 n × LowerGrid n L.length k := fun s y t ↦
    (bootSeq s y t, nbdJet4TruncAt hn getPrev L k s (decide (s = r + 1)) y t, gridSeq s y t)
  have hboot_cond : ∀ s ≤ r + 1,
      (s + 2 < r + 3) ∨ (s ≤ r + 1 ∧ 0 < k) ∨
        (s ≤ r + 1 ∧ (0 : ℕ) = k ∧ ([] : List (Fin n)).length < d) ∨
        (s = r + 1 ∧ (0 : ℕ) = k ∧ [] = L ∧ false = true) := by
    intro s hs
    by_cases hk0 : 0 < k
    · exact Or.inr (Or.inl ⟨hs, hk0⟩)
    · have hk_z : k = 0 := by omega
      subst hk_z
      have hd0 : 0 < d := by by_contra hle; apply hbase_case; exact ⟨rfl, by omega⟩
      exact Or.inr (Or.inr (Or.inl ⟨hs, rfl, hd0⟩))
  have hY_cont : ∀ s ≤ r + 1, ContinuousOn (uncurry (Y_trunc s)) (S_hb ×ˢ Ico (0 : ℝ) τ_fin) := by
    intro s hs
    have hx_c : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
        if s = 0 then z.1 else if s = 1 then e_last else 0) (S_hb ×ˢ Ico (0 : ℝ) τ_fin) := by
      split_ifs <;> [exact continuousOn_fst; exact continuousOn_const; exact continuousOn_const]
    have hboot_c : ContinuousOn (uncurry (bootSeq s)) (S_hb ×ˢ Ico (0 : ℝ) τ_fin) :=
      hx_c.prodMk (nbdJet4Trunc_cont hn (L := L) getPrev hgetPrev_cont []
        (fun _ h ↦ by simp at h) 0 s false (hboot_cond s hs))
    have hcur_c : ContinuousOn (uncurry (nbdJet4TruncAt hn getPrev L k s (decide (s = r + 1))))
        (S_hb ×ˢ Ico (0 : ℝ) τ_fin) := by
      refine nbdJet4Trunc_cont hn (L := L) getPrev hgetPrev_cont L hL_tan k s _ ?_
      by_cases hsr : s = r + 1
      · right; right; right; simp [hsr]
      · left; omega
    have hgrid_c : ContinuousOn (uncurry (gridSeq s)) (S_hb ×ˢ Ico (0 : ℝ) τ_fin) := by
      dsimp only [uncurry, gridSeq]
      refine hx_c.prodMk ((continuousOn_pi.mpr fun l ↦ continuousOn_pi.mpr fun σ ↦
        continuousOn_pi.mpr fun j ↦ ?_).prodMk
        (continuousOn_pi.mpr fun l ↦ continuousOn_pi.mpr fun σ ↦ ?_))
      · split_ifs with hσ
        · refine nbdJet4Trunc_cont hn (L := L) getPrev hgetPrev_cont (List.ofFn σ)
            (fun q hq ↦ ?_) j.val s false (Or.inr (Or.inl ⟨hs, j.isLt⟩))
          rw [List.mem_ofFn] at hq; rcases hq with ⟨q, rfl⟩; exact hσ q
        · exact continuousOn_const
      · split_ifs with hσ
        · refine nbdJet4Trunc_cont hn (L := L) getPrev hgetPrev_cont (List.ofFn σ)
            (fun q hq ↦ ?_) k s false
            (Or.inr (Or.inr (Or.inl ⟨hs, rfl, by rw [List.length_ofFn, ← hd_eq]; exact l.isLt⟩)))
          rw [List.mem_ofFn] at hq; rcases hq with ⟨q, rfl⟩; exact hσ q
        · exact continuousOn_const
    exact hboot_c.prodMk (hcur_c.prodMk hgrid_c)
  let w_num : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦
    getPrev (List.replicate (r + 1) (lastIdx hn) ++ L) (k + 1) y t -
      fderiv ℝ H_op (Y_trunc 0 y t) (Y_trunc (r + 1) y t) -
      ΦStep H_op (r + 1) (fun j : Fin (r + 1) ↦ Y_trunc j.val y t)
  refine ⟨fun y t ↦ w_num y t / A_last y t, ?_, ?_⟩
  · refine ContinuousOn.div ?_ hA_cont
      (fun z hz ↦ ne_of_gt (lt_of_lt_of_le hlam₁ (hA_pos z.1 hz.1 z.2 hz.2)))
    have h1 := hgetPrev_cont (List.replicate (r + 1) (lastIdx hn) ++ L) (k + 1)
      (by left; rw [nbdCount_rep hn _ hL_tan]; omega)
    have hfd_c : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
        fderiv ℝ H_op (Y_trunc 0 z.1 z.2) (Y_trunc (r + 1) z.1 z.2))
        (S_hb ×ˢ Ico (0 : ℝ) τ_fin) :=
      (((hH_cd.fderiv_right (m := ∞) (by simp)).continuous.comp_continuousOn
        (hY_cont 0 (Nat.zero_le _))).clm_apply (hY_cont (r + 1) le_rfl))
    have hphi_c := continuousOn_nbdPhiStep hH_cd (r + 1) (S := S_hb ×ˢ Ico (0 : ℝ) τ_fin)
      (Y := Y_trunc) (fun j ↦ hY_cont j.val (by omega))
    exact (h1.sub hfd_c).sub hphi_c
  · intro y hy t ht
    have : ContinuousSMul ℝ (LowerGrid n L.length k) := inferInstance
    have : ContinuousSMul ℝ (BootJet4 n × LowerGrid n L.length k) := inferInstance
    have : ContinuousSMul ℝ (BootJetSpace n × BootJet4 n × LowerGrid n L.length k) := inferInstance
    let Yc : ℕ → EuclideanSpace ℝ (Fin n) → ℝ →
        BootJetSpace n × BootJet4 n × LowerGrid n L.length k := fun s x' t' ↦
      (((if s = 0 then x' else if s = 1 then e_last else 0, nbdCanonJet4 hn u_raw [] 0 s x' t')),
        nbdCanonJet4 hn u_raw L k s x' t',
        ((if s = 0 then x' else if s = 1 then e_last else 0),
          fun l σ j ↦ if ∀ q : Fin l.val, σ q ≠ lastIdx hn then
            nbdCanonJet4 hn u_raw (List.ofFn σ) j.val s x' t' else 0,
          fun l σ ↦ if ∀ q : Fin l.val, σ q ≠ lastIdx hn then
            nbdCanonJet4 hn u_raw (List.ofFn σ) k s x' t' else 0))
    have hYc_deriv : ∀ s x' t', (x', t') ∈ U_int ×ˢ Ioo 0 τ_fin →
        HasDerivAt (fun θ : ℝ ↦ Yc s (x' + θ • e_last) t') (Yc (s + 1) x' t') 0 :=
      fun s x' t' hxt' ↦ by
      have hx : HasDerivAt (fun θ : ℝ ↦
          if s = 0 then x' + θ • e_last else if s = 1 then e_last else 0)
          (if s + 1 = 0 then x' else if s + 1 = 1 then e_last else 0) 0 := by
        rcases s with _ | _ | s
        · simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e_last).const_add x'
        · simpa using hasDerivAt_const (0 : ℝ) e_last
        · simpa using hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin n))
      have hb := nbdBoot_deriv_dir hn hO_open hu_cd s x' t' hxt'
      have hc := nbdCanonJet4_deriv hn hO_open hu_cd L k s x' t' hxt'
      have hg1 : HasDerivAt (fun θ : ℝ ↦ fun (l : Fin (L.length + 1)) (σ : Fin l.val → Fin n)
            (j : Fin k) ↦
            if ∀ q : Fin l.val, σ q ≠ lastIdx hn then
              nbdCanonJet4 hn u_raw (List.ofFn σ) j.val s (x' + θ • e_last) t' else 0)
          (fun l σ j ↦ if ∀ q : Fin l.val, σ q ≠ lastIdx hn then
            nbdCanonJet4 hn u_raw (List.ofFn σ) j.val (s + 1) x' t' else 0) 0 :=
        hasDerivAt_pi.mpr fun l ↦ hasDerivAt_pi.mpr fun σ ↦ hasDerivAt_pi.mpr fun j ↦ by
          split_ifs
          · exact nbdCanonJet4_deriv hn hO_open hu_cd (List.ofFn σ) j.val s x' t' hxt'
          · exact hasDerivAt_const (0 : ℝ) (0 : BootJet4 n)
      have hg2 : HasDerivAt (fun θ : ℝ ↦ fun (l : Fin L.length) (σ : Fin l.val → Fin n) ↦
            if ∀ q : Fin l.val, σ q ≠ lastIdx hn then
              nbdCanonJet4 hn u_raw (List.ofFn σ) k s (x' + θ • e_last) t' else 0)
          (fun l σ ↦ if ∀ q : Fin l.val, σ q ≠ lastIdx hn then
            nbdCanonJet4 hn u_raw (List.ofFn σ) k (s + 1) x' t' else 0) 0 :=
        hasDerivAt_pi.mpr fun l ↦ hasDerivAt_pi.mpr fun σ ↦ by
          split_ifs
          · exact nbdCanonJet4_deriv hn hO_open hu_cd (List.ofFn σ) k s x' t' hxt'
          · exact hasDerivAt_const (0 : ℝ) (0 : BootJet4 n)
      have hg := hx.prodMk (hg1.prodMk hg2)
      exact hb.prodMk (hc.prodMk hg)
    have hid := iterated_singleDir_deriv_comp hH_cd hO_open Yc hYc_deriv (r + 1)
      (by omega) y t ⟨hy, ht⟩
    have hev_op : ∀ x' ∈ U_int, ∀ t' ∈ Ioo (0 : ℝ) τ_fin,
        H_op (Yc 0 x' t') = canonPartial u_raw L (k + 1) x' t' := by
      intro x' hx' t' ht'
      let tt : Icc (0 : ℝ) τ_fin := ⟨t', Ioo_subset_Icc_self ht'⟩
      have hj0 := jet4_eq_canon_of_open hU_open le_rfl hu_cd [] 0
        (fun z hz s hs ↦ hW_tan_canon [] 0 (fun _ h ↦ by simp at h) z hz s hs) hx' ht'
      have hjL := jet4_eq_canon_of_open hU_open le_rfl hu_cd L k
        (fun z hz s hs ↦ hW_tan_canon L k hL_tan z hz s hs) hx' ht'
      have hb0 : (Yc 0 x' t').1 = bootJetOf (W_tan [] 0) x' tt := by
        dsimp only [Yc, nbdCanonJet4]; rw [bootJetOf_apply, hj0]; rfl
      have hc0 : (Yc 0 x' t').2.1 = jet4Of (W_tan L k) x' tt := by
        dsimp only [Yc, nbdCanonJet4]; rw [hjL]; rfl
      have hg0 : (Yc 0 x' t').2.2 = evalTangLowerGrid hn W_tan L.length k x' tt := by
        dsimp only [Yc]
        rw [evalTangLowerGrid_apply]
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · funext l σ j
          dsimp only
          split_ifs with hσ
          · have hj_σ := jet4_eq_canon_of_open hU_open le_rfl hu_cd (List.ofFn σ) j.val
              (fun z hz s hs ↦ hW_tan_canon (List.ofFn σ) j.val (fun q hq ↦ by
                rw [List.mem_ofFn] at hq; rcases hq with ⟨q, rfl⟩; exact hσ q) z hz s hs) hx' ht'
            dsimp only [nbdCanonJet4]; rw [hj_σ]; rfl
          · rfl
        · funext l σ
          dsimp only
          split_ifs with hσ
          · have hj_σ := jet4_eq_canon_of_open hU_open le_rfl hu_cd (List.ofFn σ) k
              (fun z hz s hs ↦ hW_tan_canon (List.ofFn σ) k (fun q hq ↦ by
                rw [List.mem_ofFn] at hq; rcases hq with ⟨q, rfl⟩; exact hσ q) z hz s hs) hx' ht'
            dsimp only [nbdCanonJet4]; rw [hj_σ]; rfl
          · rfl
      have hx_mem : x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∧ 0 < x' (lastIdx hn) := hx'
      dsimp only [H_op]
      rw [hb0, hc0, hg0, ← hW_tan_pde L hL_tan k hk_cond x' ⟨hx_mem.1, hx_mem.2.le⟩ tt]
      exact hW_tan_canon L (k + 1) hL_tan x' hx' t' ht'
    have h_lhs_eq : canonDirDeriv e_last (fun x' t' ↦ H_op (Yc 0 x' t')) (r + 1) y t =
        getPrev (List.replicate (r + 1) (lastIdx hn) ++ L) (k + 1) y t := by
      have hc_eq : ∀ s x' t', (x', t') ∈ U_int ×ˢ Ioo 0 τ_fin →
          canonDirDeriv e_last (fun a b ↦ H_op (Yc 0 a b)) s x' t' =
            canonDirDeriv e_last (canonPartial u_raw L (k + 1)) s x' t' := by
        intro s
        induction s with
        | zero => exact fun x' t' hxt' ↦ hev_op x' hxt'.1 t' hxt'.2
        | succ s ihs =>
          intro x' t' hxt'
          have hcont : ContinuousAt (fun θ : ℝ ↦ (x' + θ • e_last, t')) 0 :=
            (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).prodMk
              continuousAt_const
          have hev : (fun θ : ℝ ↦ canonDirDeriv e_last (fun a b ↦ H_op (Yc 0 a b)) s
                (x' + θ • e_last) t') =ᶠ[𝓝 0]
              fun θ : ℝ ↦ canonDirDeriv e_last (canonPartial u_raw L (k + 1)) s
                (x' + θ • e_last) t' := by
            filter_upwards [hcont.preimage_mem_nhds
              (hO_open.mem_nhds (by simpa [U_int, zero_smul, add_zero] using hxt'))] with θ hθ
            exact ihs _ _ hθ
          exact hev.deriv_eq
      rw [hc_eq (r + 1) y t ⟨hy, ht⟩, canonDirDeriv_canonPartial_eq hO_open hu_cd
        (lastIdx hn) L (k + 1) (r + 1) ⟨hy, ht⟩]
      symm
      refine hgetPrev_eq _ (k + 1) ?_ y hy t ht
      left; rw [nbdCount_rep hn _ hL_tan]; omega
    have hY_eq_sub : ∀ s ≤ r + 1,
        (Yc s y t).1 = bootSeq s y t ∧ (Yc s y t).2.2 = gridSeq s y t := by
      intro s hs
      refine ⟨?_, ?_⟩
      · have he := nbdJet4Trunc_eq hn (L := L) getPrev hgetPrev_eq [] (fun _ h ↦ by simp at h)
          0 s false (hboot_cond s hs) y hy t ht
        simp [Yc, bootSeq, he]
      · dsimp only [Yc, gridSeq]
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · funext l σ j
          dsimp only
          split_ifs with hσ
          · have he := nbdJet4Trunc_eq hn (L := L) getPrev hgetPrev_eq (List.ofFn σ)
              (fun q hq ↦ by rw [List.mem_ofFn] at hq; rcases hq with ⟨q, rfl⟩; exact hσ q)
              j.val s false (Or.inr (Or.inl ⟨hs, j.isLt⟩)) y hy t ht
            simp [he]
          · rfl
        · funext l σ
          dsimp only
          split_ifs with hσ
          · have he := nbdJet4Trunc_eq hn (L := L) getPrev hgetPrev_eq (List.ofFn σ)
              (fun q hq ↦ by rw [List.mem_ofFn] at hq; rcases hq with ⟨q, rfl⟩; exact hσ q)
              k s false (Or.inr (Or.inr (Or.inl ⟨hs, rfl, by simpa [hd_eq] using l.isLt⟩)))
              y hy t ht
            simp [he]
          · rfl
    have hY_lt : ∀ j < r + 1, Yc j y t = Y_trunc j y t := fun j hj ↦ by
      have hsub := hY_eq_sub j hj.le
      have he := nbdJet4Trunc_eq hn (L := L) getPrev hgetPrev_eq L hL_tan k j false
        (Or.inl (by omega)) y hy t ht
      exact Prod.ext hsub.1 (Prod.ext (by simpa [Yc, Y_trunc, show j ≠ r + 1 by omega] using he)
        hsub.2)
    have hY_top : Yc (r + 1) y t = Y_trunc (r + 1) y t +
        (0, (0, 0, Matrix.single (lastIdx hn) (lastIdx hn)
          (canonPartial u_raw (List.replicate (r + 3) (lastIdx hn) ++ L) k y t)), 0) := by
      have hsub := hY_eq_sub (r + 1) le_rfl
      have he := nbdJet4Trunc_eq hn (L := L) getPrev hgetPrev_eq L hL_tan k (r + 1) true
        (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))) y hy t ht
      simp only [↓reduceIte] at he
      exact Prod.ext (by simp [Y_trunc, hsub.1]) (Prod.ext (by
        dsimp only [Yc, Y_trunc]; simp only [Prod.snd_add, Prod.fst_add]; exact he)
        (by simp [Y_trunc, hsub.2]))
    have hA_eq_i : fderiv ℝ H_op (Y_trunc 0 y t)
        (0, (0, 0, Matrix.single (lastIdx hn) (lastIdx hn) (1 : ℝ)), 0) = A_last y t := by
      let q0 := Y_trunc 0 y t
      let dir0 : BootJetSpace n × BootJet4 n × LowerGrid n L.length k :=
        (0, (0, 0, Matrix.single (lastIdx hn) (lastIdx hn) (1 : ℝ)), 0)
      have hd_H : HasDerivAt (fun θ : ℝ ↦ H_op (q0 + θ • dir0)) (A_last y t) 0 := by
        have h_eq : (fun θ : ℝ ↦ H_op (q0 + θ • dir0)) = fun θ : ℝ ↦
            fderiv ℝ F_ext q0.1 (0, q0.2.1) +
              lowerPDEForcing F_ext k L hk_cond q0.2.2 +
              θ * fderiv ℝ F_ext q0.1
                (0, 0, 0, Matrix.single (lastIdx hn) (lastIdx hn) (1 : ℝ)) := by
          ext θ
          have hq1 : (q0 + θ • dir0).1 = q0.1 := by simp [dir0]
          have hq21 : (q0 + θ • dir0).2.1 =
              q0.2.1 + θ • (0, 0, Matrix.single (lastIdx hn) (lastIdx hn) (1 : ℝ)) := by
            simp [dir0]
          have hq22 : (q0 + θ • dir0).2.2 = q0.2.2 := by simp [dir0]
          dsimp only [H_op]
          rw [hq1, hq21, hq22]
          have hlin : ((0, q0.2.1 +
                θ • ((0, 0, Matrix.single (lastIdx hn) (lastIdx hn) (1 : ℝ)) : BootJet4 n)) :
                  BootJetSpace n) =
              (0, q0.2.1) + θ •
                ((0, 0, 0, Matrix.single (lastIdx hn) (lastIdx hn) (1 : ℝ)) : BootJetSpace n) := by
            refine Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) ?_))
            ext i j; simp [Matrix.single_apply]
          rw [hlin, map_add, map_smul, smul_eq_mul]; ring
        have hj0 := jet4_eq_canon_of_open hU_open le_rfl hu_cd [] 0
          (fun z hz s hs ↦ hW_tan_canon [] 0 (fun _ h ↦ by simp at h) z hz s hs) hy ht
        have hq0_eq : q0.1 = bootJetOf (W_tan [] 0) y ⟨t, Ioo_subset_Icc_self ht⟩ := by
          have hsub0 : (Yc 0 y t).1 = (Y_trunc 0 y t).1 := (hY_eq_sub 0 (Nat.zero_le _)).1
          dsimp only [q0]
          rw [← hsub0]
          dsimp only [Yc, nbdCanonJet4]
          rw [bootJetOf_apply, hj0]
          rfl
        have hmat : fderiv ℝ F_ext q0.1
            (0, 0, 0, Matrix.single (lastIdx hn) (lastIdx hn) (1 : ℝ)) = A_last y t := by
          rw [hq0_eq, hA_eq y hy t ht]
        rw [h_eq, hmat]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (A_last y t)).const_add
          (fderiv ℝ F_ext q0.1 (0, q0.2.1) + lowerPDEForcing F_ext k L hk_cond q0.2.2)
      have hd_std : HasDerivAt (fun θ : ℝ ↦ H_op (q0 + θ • dir0))
          (fderiv ℝ H_op q0 dir0) 0 := by
        have hline : HasDerivAt (fun θ : ℝ ↦ q0 + θ • dir0) dir0 0 :=
          ((hasDerivAt_id (0 : ℝ)).smul_const dir0).const_add q0 |>.congr_deriv (by simp)
        have hfd_H : HasFDerivAt H_op (fderiv ℝ H_op q0) (q0 + (0 : ℝ) • dir0) := by
          rw [zero_smul, add_zero]
          exact (hH_cd.differentiable (by simp) q0).hasFDerivAt
        exact hfd_H.comp_hasDerivAt 0 hline
      exact hd_std.unique hd_H
    rw [h_lhs_eq, hY_lt 0 (Nat.succ_pos r), hY_top, map_add] at hid
    have hphi_eq :
        (fun j : Fin (r + 1) ↦ Yc j.val y t) = fun j : Fin (r + 1) ↦ Y_trunc j.val y t :=
      funext fun j ↦ hY_lt j.val j.isLt
    rw [hphi_eq] at hid
    have hsmul : ((0, (0, 0, Matrix.single (lastIdx hn) (lastIdx hn)
          (canonPartial u_raw (List.replicate (r + 3) (lastIdx hn) ++ L) k y t)), 0) :
          BootJetSpace n × BootJet4 n × LowerGrid n L.length k) =
        canonPartial u_raw (List.replicate (r + 3) (lastIdx hn) ++ L) k y t •
          ((0, (0, 0, Matrix.single (lastIdx hn) (lastIdx hn) (1 : ℝ)), 0) :
            BootJetSpace n × BootJet4 n × LowerGrid n L.length k) := by
      ext <;> simp [Matrix.single_apply]
    have hterm : fderiv ℝ H_op (Y_trunc 0 y t)
        (0, (0, 0, Matrix.single (lastIdx hn) (lastIdx hn)
          (canonPartial u_raw (List.replicate (r + 3) (lastIdx hn) ++ L) k y t)), 0) =
        canonPartial u_raw (List.replicate (r + 3) (lastIdx hn) ++ L) k y t * A_last y t := by
      rw [hsmul, map_smul, smul_eq_mul, hA_eq_i]
    have hid' : getPrev (List.replicate (r + 1) (lastIdx hn) ++ L) (k + 1) y t =
        fderiv ℝ H_op (Y_trunc 0 y t) (Y_trunc (r + 1) y t) +
          canonPartial u_raw (List.replicate (r + 3) (lastIdx hn) ++ L) k y t * A_last y t +
          ΦStep H_op (r + 1) (fun j : Fin (r + 1) ↦ Y_trunc j.val y t) :=
      Eq.trans hid (congrArg
        (· + ΦStep H_op (r + 1) (fun j : Fin (r + 1) ↦ Y_trunc j.val y t))
        (congrArg (fderiv ℝ H_op (Y_trunc 0 y t) (Y_trunc (r + 1) y t) + ·) hterm))
    have hA_ne : A_last y t ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le hlam₁
        (hA_pos y ⟨hy.1, show (0 : ℝ) ≤ y (lastIdx hn) from hy.2.le⟩ t (Ioo_subset_Ico_self ht)))
    dsimp only [w_num]; rw [div_eq_iff hA_ne]; linarith [hid']

private lemma boundary_normal_ord_exists (hn : 0 < n)
    {F_ext : BootJetSpace n → ℝ} (hF_cd : ContDiff ℝ ∞ F_ext)
    {lam₁ r_fin τ_fin : ℝ} (hlam₁ : 0 < lam₁) (hτ_fin : 0 < τ_fin)
    (hU_open : IsOpen (ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)}))
    (hO_open : IsOpen
      ((ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)}) ×ˢ Ioo 0 τ_fin))
    (W_tan : List (Fin n) → ℕ →
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_fin)
    (u_raw : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hu_cd : ContDiffOn ℝ ∞ (uncurry u_raw)
      ((ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)}) ×ˢ Ioo 0 τ_fin))
    (hW_tan_canon : ∀ L k, (∀ q ∈ L, q ≠ lastIdx hn) →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)},
      ∀ t (ht : t ∈ Ioo (0 : ℝ) τ_fin),
        W_tan L k (slabMk y ⟨t, Ioo_subset_Icc_self ht⟩) = canonPartial u_raw L k y t)
    (hW_tan_pde : ∀ L, (∀ q ∈ L, q ≠ lastIdx hn) → ∀ k, (hk : k = 0 → 0 < L.length) →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 ≤ y (lastIdx hn)},
      ∀ t : Icc (0 : ℝ) τ_fin,
        W_tan L (k + 1) (slabMk y t) =
          fderiv ℝ F_ext (bootJetOf (W_tan [] 0) y t) (0, jet4Of (W_tan L k) y t) +
          lowerPDEForcing F_ext k L hk (evalTangLowerGrid hn W_tan L.length k y t))
    (hW_base_pde : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 ≤ y (lastIdx hn)},
      ∀ t : Icc (0 : ℝ) τ_fin, W_tan [] 1 (slabMk y t) = F_ext (bootJetOf (W_tan [] 0) y t))
    (A_last : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hA_cont : ContinuousOn (uncurry A_last)
      ((ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 ≤ y (lastIdx hn)}) ×ˢ
        Ico (0 : ℝ) τ_fin))
    (hA_pos : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 ≤ y (lastIdx hn)},
      ∀ t ∈ Ico (0 : ℝ) τ_fin, lam₁ ≤ A_last y t)
    (hA_eq : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)},
      ∀ t (ht : t ∈ Ioo (0 : ℝ) τ_fin),
        A_last y t = fderiv ℝ F_ext (bootJetOf (W_tan [] 0) y ⟨t, Ioo_subset_Icc_self ht⟩)
          (0, 0, 0, Matrix.single (lastIdx hn) (lastIdx hn) (1 : ℝ))) :
    ∀ m k d : ℕ, ∀ L : List (Fin n),
      (∀ q ∈ L, q ≠ lastIdx hn) → L.length = d →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        ContinuousOn (uncurry w)
          ((ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 ≤ y (lastIdx hn)}) ×ˢ
            Ico (0 : ℝ) τ_fin) ∧
        ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)},
        ∀ t ∈ Ioo (0 : ℝ) τ_fin,
          w y t = canonPartial u_raw (List.replicate m (lastIdx hn) ++ L) k y t := by
  let U_int := ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)}
  let S_hb := ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 ≤ y (lastIdx hn)}
  intro m
  induction m using Nat.strongRecOn with
  | ind m ihm =>
    rcases le_or_gt m 2 with hm_le2 | hm_gt2
    · intro k d L hL_tan _
      exact boundary_normal_m_le2 hn hτ_fin hU_open hO_open W_tan u_raw hu_cd hW_tan_canon
        hm_le2 k L hL_tan
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 3 := ⟨m - 3, by omega⟩
      intro k
      induction k using Nat.strongRecOn with
      | ind k ihk =>
        intro d
        induction d using Nat.strongRecOn with
        | ind d ihd =>
          intro L hL_tan hd_eq
          have h_all_lt : ∀ (M : List (Fin n)) (j : ℕ),
              (M.count (lastIdx hn) < r + 3 ∨
                (M.count (lastIdx hn) = r + 3 ∧ j < k) ∨
                (M.count (lastIdx hn) = r + 3 ∧ j = k ∧
                  (M.filter (· ≠ lastIdx hn)).length < d)) →
              ∃ w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
                ContinuousOn (uncurry w) (S_hb ×ˢ Ico (0 : ℝ) τ_fin) ∧
                ∀ y ∈ U_int, ∀ t ∈ Ioo (0 : ℝ) τ_fin,
                  w y t = canonPartial u_raw M j y t := by
            intro M j hord
            let mM := M.count (lastIdx hn)
            let LM := M.filter (· ≠ lastIdx hn)
            have hLM_tan : ∀ q ∈ LM, q ≠ lastIdx hn := fun q hq ↦ by
              simpa [LM] using (List.mem_filter.mp hq).2
            have hperm : (List.replicate mM (lastIdx hn) ++ LM).Perm M :=
              perm_replicate_count_append_filter (lastIdx hn) M
            have hex_base : ∃ w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
                ContinuousOn (uncurry w) (S_hb ×ˢ Ico (0 : ℝ) τ_fin) ∧
                ∀ y ∈ U_int, ∀ t ∈ Ioo (0 : ℝ) τ_fin,
                  w y t = canonPartial u_raw (List.replicate mM (lastIdx hn) ++ LM) j y t := by
              rcases hord with hm_lt | ⟨hm_eq, hj_lt⟩ | ⟨hm_eq, rfl, hlen_lt⟩
              · exact ihm mM hm_lt j LM.length LM hLM_tan rfl
              · dsimp only [mM]; rw [hm_eq]; exact ihk j hj_lt LM.length LM hLM_tan rfl
              · dsimp only [mM]; rw [hm_eq]; exact ihd LM.length hlen_lt LM hLM_tan rfl
            obtain ⟨w, hw_cont, hw_eq⟩ := hex_base
            refine ⟨w, hw_cont, fun y hy t ht ↦ ?_⟩
            rw [hw_eq y hy t ht, canonPartial_perm hO_open hu_cd hperm j (y, t) ⟨hy, ht⟩]
          choose W_prev hW_prev using fun p : {p : List (Fin n) × ℕ //
              p.1.count (lastIdx hn) < r + 3 ∨
              (p.1.count (lastIdx hn) = r + 3 ∧ p.2 < k) ∨
              (p.1.count (lastIdx hn) = r + 3 ∧ p.2 = k ∧
                (p.1.filter (· ≠ lastIdx hn)).length < d)} ↦
            h_all_lt p.val.1 p.val.2 p.property
          let getPrev : List (Fin n) → ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun M j y t ↦
            if h : M.count (lastIdx hn) < r + 3 ∨
                (M.count (lastIdx hn) = r + 3 ∧ j < k) ∨
                (M.count (lastIdx hn) = r + 3 ∧ j = k ∧
                  (M.filter (· ≠ lastIdx hn)).length < d)
            then W_prev ⟨(M, j), h⟩ y t else 0
          have hgetPrev_cont : ∀ M j,
              (M.count (lastIdx hn) < r + 3 ∨
                (M.count (lastIdx hn) = r + 3 ∧ j < k) ∨
                (M.count (lastIdx hn) = r + 3 ∧ j = k ∧
                  (M.filter (· ≠ lastIdx hn)).length < d)) →
              ContinuousOn (uncurry (getPrev M j)) (S_hb ×ˢ Ico (0 : ℝ) τ_fin) :=
            fun M j h ↦ by simp only [getPrev, h, ↓reduceDIte]; exact (hW_prev ⟨(M, j), h⟩).1
          have hgetPrev_eq : ∀ M j,
              (M.count (lastIdx hn) < r + 3 ∨
                (M.count (lastIdx hn) = r + 3 ∧ j < k) ∨
                (M.count (lastIdx hn) = r + 3 ∧ j = k ∧
                  (M.filter (· ≠ lastIdx hn)).length < d)) →
              ∀ y ∈ U_int, ∀ t ∈ Ioo (0 : ℝ) τ_fin,
                getPrev M j y t = canonPartial u_raw M j y t :=
            fun M j h y hy t ht ↦ by
              simp only [getPrev, h, ↓reduceDIte]; exact (hW_prev ⟨(M, j), h⟩).2 y hy t ht
          by_cases hbase_case : k = 0 ∧ d = 0
          · rcases hbase_case with ⟨rfl, rfl⟩
            rw [List.length_eq_zero_iff] at hd_eq; subst hd_eq
            exact boundary_normal_base_case hn hF_cd hlam₁ hτ_fin hU_open hO_open W_tan u_raw
              hu_cd hW_tan_canon hW_base_pde A_last hA_cont hA_pos hA_eq r getPrev
              hgetPrev_cont hgetPrev_eq
          · exact boundary_normal_ind_case hn hF_cd hlam₁ hτ_fin hU_open hO_open W_tan u_raw
              hu_cd hW_tan_canon hW_tan_pde A_last hA_cont hA_pos hA_eq hL_tan hd_eq
              hbase_case getPrev hgetPrev_cont hgetPrev_eq

/-- **All-order space-time partial derivatives on half-balls**:
Given a hierarchy `v : ℕ → ParabolicC2HolderSpace (1 / 2)` satisfying the autonomous uniformly
parabolic Dirichlet system on `(ball 0 r₀ ∩ {y | 0 ≤ y (lastIdx hn)}) × [0, τ]` with `C^∞`
initial slices on `ball 0 r₀`, produces shrunk `0 < r_fin ≤ r₀ / 8`, `0 < τ_fin ≤ min τ 1`,
and a full family `W_all L k : ℝⁿ → ℝ → ℝ` (`ContinuousOn` up to `{y (lastIdx hn) = 0}` and
`t = 0`) realizing all space-time partial derivatives on the interior quadrant. -/
theorem boundary_all_partial_derivs_halfBall (hn : 0 < n)
    {F_ext : BootJetSpace n → ℝ} (hF_cd : ContDiff ℝ ∞ F_ext) (hF_cs : HasCompactSupport F_ext)
    {lam₁ Lam₁ δ_par : ℝ} (hlam₁ : 0 < lam₁) (hLam₁ : lam₁ ≤ Lam₁) (hδ_par : 0 < δ_par)
    {K_tube : Set (BootJetSpace n)}
    (hK_par : ∀ q ∈ K_tube, IsUniformlyParabolicMatrix lam₁ Lam₁
      (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2))
    (hpar_thick : ∀ q₀ ∈ K_tube, ∀ q : BootJetSpace n, dist q q₀ ≤ δ_par →
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        (lam₁ / 2) * ‖ξ‖ ^ 2 ≤
          (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2).toQuadraticForm' ξ ∧
        (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2).toQuadraticForm' ξ ≤
          (2 * Lam₁) * ‖ξ‖ ^ 2)
    {τ : ℝ} (hτ : 0 < τ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (v : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hv_mem : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ, bootJetOf (v 0) y t ∈ K_tube)
    (hv_pde : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ, timeDerivL (v 0) (slabMk y t) = F_ext (bootJetOf (v 0) y t))
    (hv_succ : ∀ k : ℕ, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ, v (k + 1) (slabMk y t) = timeDerivL (v k) (slabMk y t))
    (hv_bdy : ∀ k : ℕ, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, y (lastIdx hn) = 0 →
      ∀ t : Icc (0 : ℝ) τ, v k (slabMk y t) = 0)
    (φ_init : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hφ_cd : ∀ k : ℕ, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, ContDiffAt ℝ ∞ (φ_init k) y)
    (hv_init : ∀ k : ℕ, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, 0 ≤ y (lastIdx hn) →
      v k (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩) = φ_init k y) :
    ∃ (r_fin τ_fin : ℝ), 0 < r_fin ∧ 0 < τ_fin ∧ ∃ (hτ_le : τ_fin ≤ τ),
      r_fin ≤ r₀ / 8 ∧ τ_fin ≤ 1 ∧
      ∃ W_all : List (Fin n) → ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin, 0 ≤ y (lastIdx hn) →
          ∀ t : Ico (0 : ℝ) τ_fin,
            W_all [] 0 y t.val =
              v 0 (slabMk y ⟨t.val, t.property.1, t.property.2.le.trans hτ_le⟩)) ∧
        (∀ L k, ContinuousOn (uncurry (W_all L k))
          ((ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 ≤ y (lastIdx hn)}) ×ˢ
            Ico (0 : ℝ) τ_fin)) ∧
        (∀ L k i, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)},
          ∀ t ∈ Ioo (0 : ℝ) τ_fin,
            HasDerivAt (fun s : ℝ ↦ W_all L k (y + s • EuclideanSpace.single i 1) t)
              (W_all (i :: L) k y t) 0) ∧
        (∀ L k, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)},
          ∀ t ∈ Ioo (0 : ℝ) τ_fin,
            HasDerivAt (fun s : ℝ ↦ W_all L k y s) (W_all L (k + 1) y t) t) := by
  classical
  obtain ⟨r_fin, τ_fin, hr_fin, hτ_fin, hτ_le, hr_le, hτ_le1, W_tan, hW_base, hW_dx, hW_dt, _⟩ :=
    boundary_tangential_bootstrap hn hF_cd hF_cs hlam₁ hLam₁ hδ_par hK_par hpar_thick hτ hr₀ v
      hv_mem hv_pde hv_succ hv_bdy φ_init hφ_cd hv_init
  let e_last : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (lastIdx hn) 1
  let U_int : Set (EuclideanSpace ℝ (Fin n)) :=
    ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 < y (lastIdx hn)}
  let S_hb : Set (EuclideanSpace ℝ (Fin n)) :=
    ball (0 : EuclideanSpace ℝ (Fin n)) r_fin ∩ {y | 0 ≤ y (lastIdx hn)}
  have hU_open : IsOpen U_int :=
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (lastIdx hn)).continuous)
  have hO_open : IsOpen (U_int ×ˢ Ioo 0 τ_fin) := hU_open.prod isOpen_Ioo
  let u_raw : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun y t ↦ W_tan [] 0 (slabMk y (projIcc 0 τ_fin hτ_fin.le t))
  have hu_cd : ContDiffOn ℝ ∞ (uncurry u_raw) (U_int ×ˢ Ioo 0 τ_fin) := by
    intro ⟨y₀, t₀⟩ ⟨hy₀, ht₀⟩
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hU_open y₀ hy₀
    have hρ_r0 : ball y₀ ρ ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₀ := fun y hy ↦
      ball_subset_ball (by linarith) (hρ_sub hy).1
    have hρ_pos_l : ∀ y ∈ ball y₀ ρ, 0 < y (lastIdx hn) := fun y hy ↦ (hρ_sub hy).2
    have hv_init_cd : ∀ k, ∀ y ∈ ball y₀ ρ,
        ContDiffAt ℝ ∞ (fun z ↦ v k (slabMk z ⟨0, left_mem_Icc.mpr hτ.le⟩)) y := fun k y hy ↦ by
      have hev : (fun z ↦ v k (slabMk z ⟨0, left_mem_Icc.mpr hτ.le⟩)) =ᶠ[𝓝 y] φ_init k :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦
          hv_init k z (hρ_r0 hz) (hρ_pos_l z hz).le
      exact (hφ_cd k y (hρ_r0 hy)).congr_of_eventuallyEq hev
    obtain ⟨_, _, hcd_int, _, _⟩ := interior_spatial_bootstrap hF_cd hF_cs hlam₁ hLam₁ hδ_par
      hK_par hpar_thick hτ v (x₀ := y₀) (r₀ := ρ) hρ_pos
      (fun y hy t ↦ hv_mem y (hρ_r0 hy) (hρ_pos_l y hy).le t)
      (fun y hy t ↦ hv_pde y (hρ_r0 hy) (hρ_pos_l y hy).le t)
      (fun k y hy t ↦ hv_succ k y (hρ_r0 hy) (hρ_pos_l y hy).le t)
      hv_init_cd
    have hmem_int : (y₀, t₀) ∈ ball y₀ (ρ / 2) ×ˢ Ioo 0 τ :=
      ⟨mem_ball_self (half_pos hρ_pos), ⟨ht₀.1, ht₀.2.trans_le hτ_le⟩⟩
    have hcd_at := hcd_int.contDiffAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds hmem_int)
    have hnhds : ball y₀ (ρ / 2) ×ˢ Ioo 0 τ_fin ∈ 𝓝 (y₀, t₀) :=
      (isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨mem_ball_self (half_pos hρ_pos), ht₀⟩
    have hev_u : uncurry u_raw =ᶠ[𝓝 (y₀, t₀)]
        uncurry (fun x t ↦ v 0 (slabMk x (projIcc 0 τ hτ.le t))) := by
      filter_upwards [hnhds] with ⟨y, t⟩ ⟨_, ht⟩
      dsimp only [uncurry, u_raw]
      have ht₁ : t ∈ Icc (0 : ℝ) τ_fin := Ioo_subset_Icc_self ht
      have ht₂ : t ∈ Icc (0 : ℝ) τ := ⟨ht₁.1, ht₁.2.trans hτ_le⟩
      rw [projIcc_of_mem hτ_fin.le ht₁, projIcc_of_mem hτ.le ht₂]
      exact hW_base 0 y ⟨t, ht₁⟩
    exact (hcd_at.congr_of_eventuallyEq hev_u).contDiffWithinAt
  have hW_tan_canon : ∀ L k, (∀ q ∈ L, q ≠ lastIdx hn) →
      ∀ y ∈ U_int, ∀ t (ht : t ∈ Ioo (0 : ℝ) τ_fin),
        W_tan L k (slabMk y ⟨t, Ioo_subset_Icc_self ht⟩) = canonPartial u_raw L k y t := by
    intro L
    induction L with
    | nil =>
      intro k _
      induction k with
      | zero =>
        intro y _ t ht
        dsimp only [u_raw]
        rw [canonPartial_nil_zero, projIcc_of_mem hτ_fin.le (Ioo_subset_Icc_self ht)]
      | succ k ih =>
        intro y hy t ht
        have hd_lhs : HasDerivAt (fun s : ℝ ↦
            W_tan [] k (slabMk y (projIcc 0 τ_fin hτ_fin.le s)))
            (W_tan [] (k + 1) (slabMk y ⟨t, Ioo_subset_Icc_self ht⟩)) t := by
          have ht_mem : t ∈ Ioo (0 : ℝ) τ_fin := ht
          have h1 := ((W_tan [] k).hasTimeDerivWithinAt y ⟨t, Ioo_subset_Icc_self ht⟩).hasDerivAt
            (Icc_mem_nhds ht_mem.1 ht_mem.2)
          have htd := hW_dt [] k (fun _ h ↦ by simp at h) y hy.1 hy.2.le
            ⟨t, Ioo_subset_Icc_self ht⟩
          rw [← htd] at h1
          simpa [timeExtension_def] using h1
        have hev_t : (fun s : ℝ ↦ W_tan [] k (slabMk y (projIcc 0 τ_fin hτ_fin.le s))) =ᶠ[𝓝 t]
            fun s : ℝ ↦ canonPartial u_raw [] k y s := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
          rw [projIcc_of_mem hτ_fin.le (Ioo_subset_Icc_self hs)]
          exact ih y hy s hs
        have hd_rhs := hasDerivAt_canonPartial_time hO_open hu_cd [] k ⟨hy, ht⟩
        exact (hd_lhs.congr_of_eventuallyEq hev_t.symm).unique hd_rhs
    | cons s L' ih =>
      intro k hL_tan y hy t ht
      have hs : s ≠ lastIdx hn := hL_tan s (by simp)
      have hL'_tan : ∀ q ∈ L', q ≠ lastIdx hn := fun q hq ↦ hL_tan q (by simp [hq])
      have h1 := hW_dx L' s k hL'_tan hs y hy.1 hy.2.le ⟨t, Ioo_subset_Icc_self ht⟩
      have hd_lhs : HasDerivAt
          (fun θ : ℝ ↦ W_tan L' k (slabMk (y + θ • EuclideanSpace.single s 1)
            ⟨t, Ioo_subset_Icc_self ht⟩))
          (W_tan (s :: L') k (slabMk y ⟨t, Ioo_subset_Icc_self ht⟩)) 0 := by
        have hline : HasDerivAt (fun θ : ℝ ↦ y + θ • EuclideanSpace.single s (1 : ℝ))
            (EuclideanSpace.single s (1 : ℝ)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
            (EuclideanSpace.single s (1 : ℝ))).const_add y
        have hfd0 : HasFDerivAt (fun z ↦ W_tan L' k (slabMk z ⟨t, Ioo_subset_Icc_self ht⟩))
            (spatialFDerivL (W_tan L' k) (slabMk y ⟨t, Ioo_subset_Icc_self ht⟩))
            (y + (0 : ℝ) • EuclideanSpace.single s 1) := by
          simpa only [zero_smul, add_zero] using
            (W_tan L' k).hasSpatialFDerivAt ⟨t, Ioo_subset_Icc_self ht⟩ y
        have hfd := hfd0.comp_hasDerivAt 0 hline
        rw [← h1] at hfd
        simpa [Function.comp_def] using hfd
      have hcont : ContinuousAt
          (fun θ : ℝ ↦ y + θ • EuclideanSpace.single s (1 : ℝ)) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have hev_x : (fun θ : ℝ ↦ W_tan L' k (slabMk (y + θ • EuclideanSpace.single s 1)
            ⟨t, Ioo_subset_Icc_self ht⟩)) =ᶠ[𝓝 0]
          fun θ : ℝ ↦ canonPartial u_raw L' k (y + θ • EuclideanSpace.single s 1) t := by
        filter_upwards [hcont.preimage_mem_nhds (hU_open.mem_nhds (by simpa using hy))] with θ hθ
        exact ih k hL'_tan _ hθ t ht
      have hd_rhs := hasDerivAt_canonPartial_space hO_open hu_cd L' k s ⟨hy, ht⟩
      exact (hd_lhs.congr_of_eventuallyEq hev_x.symm).unique hd_rhs
  have hW_tan_pde : ∀ L, (∀ q ∈ L, q ≠ lastIdx hn) → ∀ k, ∀ hk : (k = 0 → 0 < L.length),
      ∀ y ∈ S_hb, ∀ t : Icc (0 : ℝ) τ_fin,
        W_tan L (k + 1) (slabMk y t) =
          fderiv ℝ F_ext (bootJetOf (W_tan [] 0) y t) (0, jet4Of (W_tan L k) y t) +
          lowerPDEForcing F_ext k L hk (evalTangLowerGrid hn W_tan L.length k y t) := by
    intro L hL_tan k hk y hy t
    exact tangential_lowerPDEForcing_eq_on_halfBall hn hF_cd W_tan
      (M := L.length) (K := k)
      (fun L' hL'_tan _ j _ y' hy' hy_l' t' ↦ hW_dt L' j hL'_tan y' hy' hy_l' t')
      (fun L' hL'_tan _ j _ p hp y' hy' hy_l' t' ↦ hW_dx L' p j hL'_tan hp y' hy' hy_l' t')
      (fun y' hy' hy_l' t' ↦ by
        rw [hW_base 1 y' t', hv_succ 0 y' (ball_subset_ball (by linarith) hy') hy_l' _,
          hv_pde y' (ball_subset_ball (by linarith) hy') hy_l' _,
          bootJetOf_eq_of_ball_eq hτ_le (fun z s ↦ hW_base 0 z s) y' t'])
      L hL_tan le_rfl k le_rfl hk y hy.1 hy.2 t
  have hW_base_pde : ∀ y ∈ S_hb, ∀ t : Icc (0 : ℝ) τ_fin,
      W_tan [] 1 (slabMk y t) = F_ext (bootJetOf (W_tan [] 0) y t) := fun y hy t ↦ by
    rw [hW_base 1 y t, hv_succ 0 y (ball_subset_ball (by linarith) hy.1) hy.2 _,
      hv_pde y (ball_subset_ball (by linarith) hy.1) hy.2 _,
      bootJetOf_eq_of_ball_eq hτ_le (fun z s ↦ hW_base 0 z s) y t]
  let A_last : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦
    matrixPartialDeriv
      (fun R ↦ F_ext ((bootJetOf (W_tan [] 0) y (projIcc 0 τ_fin hτ_fin.le t)).1,
        (bootJetOf (W_tan [] 0) y (projIcc 0 τ_fin hτ_fin.le t)).2.1,
        (bootJetOf (W_tan [] 0) y (projIcc 0 τ_fin hτ_fin.le t)).2.2.1, R))
      (bootJetOf (W_tan [] 0) y (projIcc 0 τ_fin hτ_fin.le t)).2.2.2
      (lastIdx hn) (lastIdx hn)
  have hA_cont : ContinuousOn (uncurry A_last) (S_hb ×ˢ Ico (0 : ℝ) τ_fin) := by
    have heq : uncurry A_last = fun z ↦
        fderiv ℝ F_ext (bootJetOf (W_tan [] 0) z.1 (projIcc 0 τ_fin hτ_fin.le z.2))
          (0, 0, 0, Matrix.single (lastIdx hn) (lastIdx hn) (1 : ℝ)) := by
      ext z
      exact matrixPartialDeriv_fderiv_eq hF_cd _ (lastIdx hn) (lastIdx hn)
    rw [heq]
    have hfd : Continuous (fun q : BootJetSpace n ↦
        fderiv ℝ F_ext q (0, 0, 0, Matrix.single (lastIdx hn) (lastIdx hn) (1 : ℝ))) :=
      ((hF_cd.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const)
    exact (hfd.comp (continuous_bootJetOf hτ_fin (W_tan [] 0))).continuousOn
  have hA_pos : ∀ y ∈ S_hb, ∀ t ∈ Ico (0 : ℝ) τ_fin, lam₁ ≤ A_last y t := by
    intro y hy t ht
    have ht_icc : t ∈ Icc (0 : ℝ) τ_fin := Ico_subset_Icc_self ht
    have hmem : bootJetOf (W_tan [] 0) y (projIcc 0 τ_fin hτ_fin.le t) ∈ K_tube := by
      rw [projIcc_of_mem hτ_fin.le ht_icc,
        bootJetOf_eq_of_ball_eq hτ_le (fun z s ↦ hW_base 0 z s) y ⟨t, ht_icc⟩]
      exact hv_mem y (ball_subset_ball (by linarith) hy.1) hy.2 _
    exact parabolic_diag_pos (hK_par _ hmem) (lastIdx hn)
  have hA_eq : ∀ y ∈ U_int, ∀ t (ht : t ∈ Ioo (0 : ℝ) τ_fin),
      A_last y t = fderiv ℝ F_ext (bootJetOf (W_tan [] 0) y ⟨t, Ioo_subset_Icc_self ht⟩)
        (0, 0, 0, Matrix.single (lastIdx hn) (lastIdx hn) (1 : ℝ)) := by
    intro y hy t ht
    dsimp only [A_last]
    rw [projIcc_of_mem hτ_fin.le (Ioo_subset_Icc_self ht)]
    exact matrixPartialDeriv_fderiv_eq hF_cd _ (lastIdx hn) (lastIdx hn)
  have h_ord_ex := boundary_normal_ord_exists hn hF_cd hlam₁ hτ_fin hU_open hO_open W_tan u_raw
    hu_cd hW_tan_canon hW_tan_pde hW_base_pde A_last hA_cont hA_pos hA_eq
  choose W_ord hW_ord using fun p : {p : List (Fin n) × ℕ × ℕ // ∀ q ∈ p.1, q ≠ lastIdx hn} ↦
    h_ord_ex p.val.2.2 p.val.2.1 p.val.1.length p.val.1 p.property rfl
  let W_all : List (Fin n) → ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun L k ↦
    W_ord ⟨(L.filter (· ≠ lastIdx hn), k, L.count (lastIdx hn)), fun q hq ↦ by
      simpa using (List.mem_filter.mp hq).2⟩
  have hW_all_eq : ∀ L k, ∀ y ∈ U_int, ∀ t ∈ Ioo (0 : ℝ) τ_fin,
      W_all L k y t = canonPartial u_raw L k y t := by
    intro L k y hy t ht
    have hperm : (List.replicate (L.count (lastIdx hn)) (lastIdx hn) ++
        L.filter (· ≠ lastIdx hn)).Perm L :=
      perm_replicate_count_append_filter (lastIdx hn) L
    dsimp only [W_all]
    rw [(hW_ord _).2 y hy t ht]
    exact canonPartial_perm hO_open hu_cd hperm k (y, t) ⟨hy, ht⟩
  refine ⟨r_fin, τ_fin, hr_fin, hτ_fin, hτ_le, hr_le, hτ_le1, W_all, ?_, ?_, ?_, ?_⟩
  · intro y hy hy_l t
    have hcont1 : ContinuousOn (uncurry (W_all [] 0)) (S_hb ×ˢ Ico (0 : ℝ) τ_fin) :=
      (hW_ord _).1
    have hcont2 : ContinuousOn
        (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
          v 0 (slabMk z.1 (projIcc 0 τ hτ.le z.2)))
        (S_hb ×ˢ Ico (0 : ℝ) τ_fin) :=
      ((valueL (v 0)).continuous.comp (continuous_slabMk.comp
        (continuous_fst.prodMk ((continuous_projIcc (a := (0 : ℝ)) (b := τ)
          (h := hτ.le)).comp continuous_snd)))).continuousOn
    have heq_open : ∀ z ∈ U_int ×ˢ Ioo (0 : ℝ) τ_fin,
        W_all [] 0 z.1 z.2 = v 0 (slabMk z.1 (projIcc 0 τ hτ.le z.2)) := by
      intro z hz
      rw [hW_all_eq [] 0 z.1 hz.1 z.2 hz.2, canonPartial_nil_zero]
      dsimp only [u_raw]
      have ht₁ : z.2 ∈ Icc (0 : ℝ) τ_fin := Ioo_subset_Icc_self hz.2
      have ht₂ : z.2 ∈ Icc (0 : ℝ) τ := ⟨ht₁.1, ht₁.2.trans hτ_le⟩
      rw [projIcc_of_mem hτ_fin.le ht₁, projIcc_of_mem hτ.le ht₂]
      exact hW_base 0 z.1 ⟨z.2, ht₁⟩
    have hseq_lim : ∀ z₀ ∈ S_hb ×ˢ Ico (0 : ℝ) τ_fin,
        W_all [] 0 z₀.1 z₀.2 = v 0 (slabMk z₀.1 (projIcc 0 τ hτ.le z₀.2)) := by
      intro ⟨y₀, t₀⟩ ⟨hy₀, ht₀⟩
      have hy_dist : ‖y₀‖ < r_fin := by simpa [mem_ball, dist_zero_right] using hy₀.1
      let δy : ℝ := r_fin - ‖y₀‖
      have hδy : 0 < δy := sub_pos.mpr hy_dist
      let δt : ℝ := τ_fin - t₀
      have hδt : 0 < δt := sub_pos.mpr ht₀.2
      let seq : ℕ → EuclideanSpace ℝ (Fin n) × ℝ := fun m ↦
        (y₀ + (δy / ((m : ℝ) + 2)) • e_last, t₀ + δt / ((m : ℝ) + 2))
      have hseq_mem : ∀ m : ℕ, seq m ∈ U_int ×ˢ Ioo (0 : ℝ) τ_fin := fun m ↦ by
        have hm_pos : (0 : ℝ) < δy / ((m : ℝ) + 2) := by positivity
        have hm_lt : δy / ((m : ℝ) + 2) < δy :=
          div_lt_self hδy (by linarith [show (0 : ℝ) ≤ m by positivity])
        have hmt_pos : (0 : ℝ) < δt / ((m : ℝ) + 2) := by positivity
        have hmt_lt : δt / ((m : ℝ) + 2) < δt :=
          div_lt_self hδt (by linarith [show (0 : ℝ) ≤ m by positivity])
        refine ⟨⟨?_, ?_⟩, ⟨by linarith [ht₀.1], by dsimp only [δt] at hmt_lt; linarith⟩⟩
        · rw [mem_ball, dist_zero_right]
          calc ‖y₀ + (δy / ((m : ℝ) + 2)) • e_last‖
              ≤ ‖y₀‖ + ‖(δy / ((m : ℝ) + 2)) • e_last‖ := norm_add_le _ _
            _ = ‖y₀‖ + δy / ((m : ℝ) + 2) := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm_pos]
                simp [e_last]
            _ < ‖y₀‖ + δy := by linarith
            _ = r_fin := by dsimp only [δy]; ring
        · change 0 < (y₀ + (δy / ((m : ℝ) + 2)) • e_last) (lastIdx hn)
          have hyl : (0 : ℝ) ≤ y₀ (lastIdx hn) := hy₀.2
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_last,
            PiLp.single_apply, ↓reduceIte, mul_one]
          linarith
      have hseq_tend : Tendsto seq atTop (𝓝 (y₀, t₀)) := by
        have h0y : Tendsto (fun m : ℕ ↦ δy / ((m : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h0t : Tendsto (fun m : ℕ ↦ δt / ((m : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1t : Tendsto (fun m : ℕ ↦ y₀ + (δy / ((m : ℝ) + 2)) • e_last) atTop (𝓝 y₀) := by
          simpa using tendsto_const_nhds.add (h0y.smul_const e_last)
        have h2t : Tendsto (fun m : ℕ ↦ t₀ + δt / ((m : ℝ) + 2)) atTop (𝓝 t₀) := by
          simpa using tendsto_const_nhds.add h0t
        exact h1t.prodMk_nhds h2t
      have hseq_mem_S : ∀ m : ℕ, seq m ∈ S_hb ×ˢ Ico (0 : ℝ) τ_fin := fun m ↦
        ⟨⟨(hseq_mem m).1.1, show (0 : ℝ) ≤ (seq m).1 (lastIdx hn) from le_of_lt (hseq_mem m).1.2⟩,
          Ioo_subset_Ico_self (hseq_mem m).2⟩
      have h1 := (hcont1 (y₀, t₀) ⟨hy₀, ht₀⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
          (Eventually.of_forall hseq_mem_S))
      have h2 := (hcont2 (y₀, t₀) ⟨hy₀, ht₀⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
          (Eventually.of_forall hseq_mem_S))
      exact tendsto_nhds_unique h1
        (h2.congr' (Eventually.of_forall fun m ↦ (heq_open (seq m) (hseq_mem m)).symm))
    have h_eq := hseq_lim (y, t.val) ⟨⟨hy, hy_l⟩, t.property⟩
    rwa [projIcc_of_mem hτ.le ⟨t.property.1, t.property.2.le.trans hτ_le⟩] at h_eq
  · intro L k; exact (hW_ord _).1
  · intro L k i y hy t ht
    have hcont : ContinuousAt
        (fun s : ℝ ↦ y + s • EuclideanSpace.single i (1 : ℝ)) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hev : (fun s : ℝ ↦ W_all L k (y + s • EuclideanSpace.single i 1) t) =ᶠ[𝓝 0]
        fun s : ℝ ↦ canonPartial u_raw L k (y + s • EuclideanSpace.single i 1) t := by
      filter_upwards [hcont.preimage_mem_nhds
        (hU_open.mem_nhds (by simpa [U_int, zero_smul, add_zero] using hy))] with s hs
      exact hW_all_eq L k _ hs t ht
    rw [hW_all_eq (i :: L) k y hy t ht]
    exact (hasDerivAt_canonPartial_space hO_open hu_cd L k i ⟨hy, ht⟩).congr_of_eventuallyEq hev
  · intro L k y hy t ht
    have hev : (fun s : ℝ ↦ W_all L k y s) =ᶠ[𝓝 t] fun s : ℝ ↦ canonPartial u_raw L k y s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hW_all_eq L k y hy s hs
    rw [hW_all_eq L (k + 1) y hy t ht]
    exact (hasDerivAt_canonPartial_time hO_open hu_cd L k ⟨hy, ht⟩).congr_of_eventuallyEq hev
end BoundaryNormalBootstrap
end TauCeti.PDE
end
