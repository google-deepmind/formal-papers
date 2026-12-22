module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import PaperLib.Geometry.Convex.MixedVolume.SimplePolytope
public import PaperLib.LinearAlgebra.BilinearForm.HyperbolicSignature

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Analysis.Convex.Measure
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

/-!
# Simple-Polytope Aleksandrov–Fenchel Hyperbolicity

This module proves the **Simple-Polytope Aleksandrov–Fenchel Hyperbolicity Theorem** (Schneider,
*Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., §7.3; Shenfeld–van Handel) on the open
realization cone `T.cone` of any simple polytope type `T : Convex.SimplePolytopeType n N` (`2 ≤ n`):

- **Recursive polytope mixed volume form (`Convex.SimplePolytopeType.mixedVolForm`)**: canonical
  `n`-multilinear functional on `Fin N → ℝ` defined recursively along facets, agreeing with
  `volume.real (halfspacePolytope T.normals h)` on `T.cone`, permutation-symmetric, satisfying
  alternating-sum polarization, annihilating `translationSubspace T.normals`, and strictly positive
  on `T.cone`.
- **Diagonal Brunn–Minkowski hyperbolicity (`isHyperbolicForm_mixedBilinForm_const`)** and
  **homotopy invariance of inertia (`QuadraticForm.sigPos_eq_of_continuous_nondegenerate_Icc`)**.
- **Inductive radical and Aleksandrov–Fenchel hyperbolicity
  (`ker_mixedBilinForm_eq_translationSubspace`, `isHyperbolicForm_mixedBilinForm`,
  `mixedBilinForm_mul_self_le_sq_of_mem_cone`, `sigPos_mixedBilinForm_eq_one`)**, together with
  concrete `[Nontrivial]` witnesses on `Convex.squareSimplePolytopeType`.

## Main declarations

- `QuadraticForm.sigPos_eq_of_continuous_nondegenerate_Icc`
- `Convex.SimplePolytopeType.mixedVolForm`
- `Convex.SimplePolytopeType.mixedVolForm_diag`
- `Convex.SimplePolytopeType.mixedVolForm_comp_perm`
- `Convex.SimplePolytopeType.mixedVolForm_eq_alternating_sum_volume`
- `Convex.SimplePolytopeType.mixedVolForm_eq_zero_of_mem_translationSubspace`
- `Convex.SimplePolytopeType.mixedVolForm_pos`
- `Convex.SimplePolytopeType.mixedBilinForm`
- `Convex.SimplePolytopeType.isHyperbolicForm_mixedBilinForm_const`
- `Convex.SimplePolytopeType.ker_mixedBilinForm_eq_translationSubspace`
- `Convex.SimplePolytopeType.isHyperbolicForm_mixedBilinForm`
- `Convex.SimplePolytopeType.mixedBilinForm_mul_self_le_sq_of_mem_cone`
- `Convex.SimplePolytopeType.sigPos_mixedBilinForm_eq_one`
-/

public section

noncomputable section

open Set Finset Filter MeasureTheory Module
open scoped RealInnerProductSpace Pointwise Topology ENNReal

/-! ### Homotopy invariance of positive inertia for continuous nondegenerate quadratic forms -/

namespace QuadraticForm

section HomotopySignature

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

private lemma eventually_sigPos_le {Q : ℝ → _root_.QuadraticForm ℝ W}
    (hcont : Continuous fun p : ℝ × W ↦ Q p.1 p.2) (t₀ : ℝ) :
    ∀ᶠ t in 𝓝 t₀, _root_.sigPos (Q t₀) ≤ _root_.sigPos (Q t) := by
  obtain ⟨U, hU_dim, hU_pos⟩ := exists_finrank_eq_sigPos_and_posDef (Q t₀)
  let G : Set (ℝ × U) := {p | 0 < Q p.1 p.2.val}
  have hG_open : IsOpen G := isOpen_lt continuous_const
    (hcont.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
  have hsub : ({t₀} : Set ℝ) ×ˢ Metric.sphere (0 : U) 1 ⊆ G := by
    rintro ⟨t, u⟩ ⟨ht, hu⟩
    rw [Set.mem_singleton_iff] at ht; subst ht
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    exact hU_pos u fun h0 ↦ by simp [h0] at hu_norm
  obtain ⟨V₁, V₂, hV₁_open, _, ht₀V₁, hSV₂, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere (0 : U) 1) hG_open hsub
  refine Filter.mem_of_superset (hV₁_open.mem_nhds (ht₀V₁ (Set.mem_singleton t₀))) fun t ht ↦ ?_
  rw [← hU_dim]
  refine le_sigPos_of_posDef (Q t) fun v hv ↦ ?_
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : U := ‖v‖⁻¹ • v
  have hu_sph : u ∈ Metric.sphere (0 : U) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le),
      inv_mul_cancel₀ hnv.ne']
  have hQu : 0 < Q t u.val := @hprod (t, u) ⟨ht, hSV₂ hu_sph⟩
  have hv_eq : v = ‖v‖ • u := by rw [smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
  rw [QuadraticMap.restrict_apply, hv_eq, Submodule.coe_smul_of_tower, (Q t).map_smul, smul_eq_mul]
  exact mul_pos (mul_pos hnv hnv) hQu

/-- **Homotopy invariance of positive index of inertia**: for a continuous family
`Q : ℝ → QuadraticForm ℝ W` on a finite-dimensional real normed space `W` such that `Q t` is
nondegenerate for every `t ∈ Set.Icc 0 1`, `sigPos (Q 0) = sigPos (Q 1)`. -/
theorem sigPos_eq_of_continuous_nondegenerate_Icc {Q : ℝ → _root_.QuadraticForm ℝ W}
    (hcont : Continuous fun p : ℝ × W ↦ Q p.1 p.2)
    (hnondeg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Q t).Nondegenerate) :
    _root_.sigPos (Q 0) = _root_.sigPos (Q 1) := by
  let f : Set.Icc (0 : ℝ) 1 → ℕ := fun t ↦ _root_.sigPos (Q t.val)
  have hlc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro t₀
    have hpos := continuous_subtypeVal.continuousAt.eventually (eventually_sigPos_le hcont t₀.val)
    let Qneg : ℝ → _root_.QuadraticForm ℝ W := fun t ↦ -Q t
    have hcont_neg : Continuous fun p : ℝ × W ↦ Qneg p.1 p.2 := by
      simpa [Qneg] using hcont.neg
    have hneg : ∀ᶠ t : Set.Icc (0 : ℝ) 1 in 𝓝 t₀,
        _root_.sigNeg (Q t₀.val) ≤ _root_.sigNeg (Q t.val) := by
      simpa only [Qneg, sigPos_neg] using
        continuous_subtypeVal.continuousAt.eventually (eventually_sigPos_le hcont_neg t₀.val)
    filter_upwards [hpos, hneg] with t hle_pos hle_neg
    have hsum_t := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate (Q t.val)
        (hnondeg t.val t.property)
    have hsum_0 := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate (Q t₀.val)
        (hnondeg t₀.val t₀.property)
    dsimp only [f]; omega
  have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace ⟨Set.nonempty_Icc.mpr zero_le_one, isPreconnected_Icc⟩
  exact hlc.apply_eq_of_preconnectedSpace ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩

end HomotopySignature

end QuadraticForm

namespace Convex

/-! ### Symmetric multilinear map polarization, continuity, and diagonal derivative helpers -/

section MultilinearHelpers

private def permConsZero {k : ℕ} (ρ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.cases 0 fun r ↦ (ρ r).succ
  invFun := Fin.cases 0 fun r ↦ (ρ.symm r).succ
  left_inv j := Fin.cases rfl (fun _ ↦ by simp) j
  right_inv j := Fin.cases rfl (fun _ ↦ by simp) j

private lemma cons_comp_permConsZero {k : ℕ} {α : Type*} (z : α) (w : Fin k → α)
    (ρ : Equiv.Perm (Fin k)) : Fin.cons z (w ∘ ρ) = Fin.cons z w ∘ permConsZero ρ := by
  ext j; exact Fin.cases rfl (fun _ ↦ rfl) j

private lemma sum_powerset_neg_one_pow_card_aux {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have hneg : ∑ t ∈ s.powerset, (-1 : ℝ) ^ (insert a t).card =
          -(∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Finset.card_insert_of_notMem fun h ↦ ha (Finset.mem_powerset.mp ht h), pow_succ]; ring
      rw [hneg, add_neg_cancel, ite_eq_right (Finset.insert_nonempty a s).ne_empty]
    · intro x hx y hy hxy
      simpa [Finset.erase_insert fun h ↦ ha (Finset.mem_powerset.mp hx h),
        Finset.erase_insert fun h ↦ ha (Finset.mem_powerset.mp hy h)] using congrArg (·.erase a) hxy
    · rw [Finset.disjoint_left]; rintro t ht ht'
      rcases Finset.mem_image.mp ht' with ⟨u, _, rfl⟩
      exact ha (Finset.mem_powerset.mp ht (Finset.mem_insert_self a u))

private lemma sum_filter_subset_neg_one_pow_sub_aux {k : ℕ} (S : Finset (Fin k)) :
    ∑ I ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun I ↦ S ⊆ I),
        (-1 : ℝ) ^ (k - I.card) = if S = Finset.univ then 1 else 0 := by
  have hbij : ∑ I ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun I ↦ S ⊆ I),
        (-1 : ℝ) ^ (k - I.card) = ∑ J ∈ Sᶜ.powerset, (-1 : ℝ) ^ J.card := by
    refine Finset.sum_bij (fun I _ ↦ Iᶜ)
      (fun I hI ↦ Finset.mem_powerset.mpr
        (Finset.compl_subset_compl.mpr (Finset.mem_filter.mp hI).2))
      (fun _ _ _ _ h ↦ compl_injective h)
      (fun J hJ ↦ ⟨Jᶜ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [compl_compl] using Finset.compl_subset_compl.mpr (Finset.mem_powerset.mp hJ)⟩,
        compl_compl J⟩)
      fun I _ ↦ by simpa [Fintype.card_fin] using congrArg ((-1 : ℝ) ^ ·) (Finset.card_compl I).symm
  rw [hbij, sum_powerset_neg_one_pow_card_aux]
  by_cases hS : S = Finset.univ
  · simp [hS]
  · simp [hS, show Sᶜ ≠ ∅ from fun h ↦ hS (by simpa using congrArg compl h)]

private lemma sum_alternating_diag_add {k : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ E) ℝ) (q : E) (x : Fin k → E) :
    ∑ I : Finset (Fin k), (-1 : ℝ) ^ (k - I.card) * M (fun _ ↦ q + ∑ i ∈ I, x i) =
      ∑ τ : Equiv.Perm (Fin k), M (x ∘ τ) := by
  classical
  let y : Option (Fin k) → E := fun o ↦ Option.elim o q x
  let J : Finset (Fin k) → Finset (Option (Fin k)) :=
    fun I ↦ insert none (I.map Function.Embedding.some)
  let S : (Fin k → Option (Fin k)) → Finset (Fin k) :=
    fun f ↦ Finset.univ.filter fun i ↦ ∃ r : Fin k, f r = some i
  have hexp : ∀ I : Finset (Fin k), M (fun _ ↦ q + ∑ i ∈ I, x i) =
      ∑ f ∈ (Finset.univ : Finset (Fin k → Option (Fin k))).filter (fun f ↦ S f ⊆ I),
        M (fun r ↦ y (f r)) := fun I ↦ by
    rw [show (fun _ : Fin k ↦ q + ∑ i ∈ I, x i) = fun _ ↦ ∑ o ∈ J I, y o from
      funext fun _ ↦ by rw [Finset.sum_insert (by simp), Finset.sum_map]; rfl,
      M.map_sum_finset (fun _ ↦ y) (fun _ ↦ J I)]
    refine Finset.sum_congr (Finset.ext fun f ↦ ?_) fun _ _ ↦ rfl
    simp only [Fintype.mem_piFinset, J, Finset.mem_insert, Finset.mem_map,
      Function.Embedding.some_apply, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.subset_iff, S]
    refine ⟨fun hf i ⟨r, hfr⟩ ↦ ?_, fun hsub r ↦ ?_⟩
    · rcases hf r with hnone | ⟨j, hjI, hsome⟩
      · simp [hfr] at hnone
      · rw [hfr] at hsome; exact Option.some.inj hsome ▸ hjI
    · cases hfr : f r with
      | none => exact Or.inl rfl
      | some i => exact Or.inr ⟨i, hsub ⟨r, hfr⟩, rfl⟩
  calc
    ∑ I : Finset (Fin k), (-1 : ℝ) ^ (k - I.card) * M (fun _ ↦ q + ∑ i ∈ I, x i)
        = ∑ I : Finset (Fin k),
            ∑ f ∈ (Finset.univ : Finset (Fin k → Option (Fin k))).filter (fun f ↦ S f ⊆ I),
              (-1 : ℝ) ^ (k - I.card) * M (fun r ↦ y (f r)) :=
          Finset.sum_congr rfl fun I _ ↦ by rw [hexp I, Finset.mul_sum]
    _ = ∑ f : Fin k → Option (Fin k),
          (∑ I ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun I ↦ S f ⊆ I),
            (-1 : ℝ) ^ (k - I.card)) * M (fun r ↦ y (f r)) := by
          simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun I _ ↦ by split_ifs <;> simp
    _ = ∑ f ∈ (Finset.univ : Finset (Fin k → Option (Fin k))).filter (fun f ↦ S f = Finset.univ),
          M (fun r ↦ y (f r)) := by
          simp_rw [sum_filter_subset_neg_one_pow_sub_aux, ite_mul, one_mul, zero_mul,
            Finset.sum_filter]
    _ = ∑ τ : Equiv.Perm (Fin k), M (x ∘ τ) := by
          symm
          refine Finset.sum_bij (fun τ _ r ↦ some (τ r)) ?_ ?_ ?_ fun _ _ ↦ rfl
          · intro τ _
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.eq_univ_iff_forall.mpr fun i ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, τ.symm i, by simp⟩⟩
          · intro τ₁ _ τ₂ _ h; ext r
            have hr := congr_fun h r; simp only [Option.some.injEq] at hr
            exact congrArg Fin.val hr
          · intro f hf
            have hfull := Finset.eq_univ_iff_forall.mp (Finset.mem_filter.mp hf).2
            choose g hg using fun i : Fin k ↦ (Finset.mem_filter.mp (hfull i)).2
            have hginj : Function.Injective g := fun i₁ i₂ heq ↦
              Option.some.inj ((hg i₁).symm.trans (heq ▸ hg i₂))
            let e : Equiv.Perm (Fin k) :=
              Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, rfl⟩)
            exact ⟨e.symm, Finset.mem_univ _, funext fun r ↦
              (hg (e.symm r)).symm.trans (congrArg f (e.apply_symm_apply r))⟩

private lemma eq_of_diag_eq_on_open {k N : ℕ}
    {P Q : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ Fin N → ℝ) ℝ}
    (hPsym : ∀ (σ : Equiv.Perm (Fin k)) (x : Fin k → Fin N → ℝ), P (x ∘ σ) = P x)
    (hQsym : ∀ (σ : Equiv.Perm (Fin k)) (x : Fin k → Fin N → ℝ), Q (x ∘ σ) = Q x)
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hdiag : ∀ h ∈ U, P (fun _ ↦ h) = Q (fun _ ↦ h)) : P = Q := by
  obtain ⟨q, hq⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU q hq
  ext x
  let B : ℝ := ∑ i : Fin k, ‖x i‖ + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) one_pos
  let t : ℝ := r / (2 * B)
  have ht : 0 < t := div_pos hr (mul_pos two_pos hB)
  have hmem : ∀ I : Finset (Fin k), q + ∑ i ∈ I, t • x i ∈ U := fun I ↦ hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, ← Finset.smul_sum, norm_smul,
      Real.norm_of_nonneg ht.le]
    have hle := (norm_sum_le I x).trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _)
    have hmul := mul_lt_mul_of_pos_left (hle.trans_lt (lt_add_one _)) ht
    have htB : t * B = r / 2 := by dsimp [t]; field_simp [hB.ne']
    linarith
  have hsum_eq :
      ∑ I : Finset (Fin k), (-1 : ℝ) ^ (k - I.card) * P (fun _ ↦ q + ∑ i ∈ I, t • x i) =
        ∑ I : Finset (Fin k), (-1 : ℝ) ^ (k - I.card) * Q (fun _ ↦ q + ∑ i ∈ I, t • x i) :=
    Finset.sum_congr rfl fun I _ ↦ by rw [hdiag _ (hmem I)]
  rw [sum_alternating_diag_add P, sum_alternating_diag_add Q] at hsum_eq
  have heval : ∀ (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ Fin N → ℝ) ℝ),
      (∀ (σ : Equiv.Perm (Fin k)) (z : Fin k → Fin N → ℝ), M (z ∘ σ) = M z) →
      ∑ τ : Equiv.Perm (Fin k), M ((fun i ↦ t • x i) ∘ τ) =
        (k.factorial : ℝ) * t ^ k * M x := fun M hsym ↦ by
    have hterm : ∀ τ : Equiv.Perm (Fin k), M ((fun i ↦ t • x i) ∘ τ) = t ^ k * M x := fun τ ↦ by
      rw [show ((fun i ↦ t • x i) ∘ τ) = fun r ↦ t • (x ∘ τ) r from rfl, M.map_smul_univ]
      simp [hsym τ x, smul_eq_mul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, mul_assoc]
  rw [heval P hPsym, heval Q hQsym] at hsum_eq
  exact mul_left_cancel₀
    (mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero) (pow_ne_zero k ht.ne')) hsum_eq

private lemma multilinearMap_diag_add_smul {k : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ E) ℝ) (q v : E) (t : ℝ) :
    M (fun _ ↦ q + t • v) =
      ∑ s : Finset (Fin k), t ^ s.card * M (s.piecewise (fun _ ↦ v) (fun _ ↦ q)) := by
  classical
  have hpw : ∀ (s : Finset (Fin k)) (y : Fin k → E), (∀ j ∈ s, y j = v) →
      M (s.piecewise (fun _ ↦ t • v) y) = t ^ s.card * M y := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert r s hr ih =>
      intro y hy
      have hupd_eq : Function.update (s.piecewise (fun _ ↦ t • v) y) r v =
          s.piecewise (fun _ ↦ t • v) y := funext fun j ↦ by
        by_cases hj : j = r
        · subst hj
          rw [Function.update_self, s.piecewise_eq_of_notMem (fun _ ↦ t • v) y hr,
            hy j (Finset.mem_insert_self j s)]
        · rw [Function.update_of_ne hj]
      rw [Finset.piecewise_insert, M.map_update_smul, RingHom.id_apply, smul_eq_mul, hupd_eq,
        ih y fun j hj ↦ hy j (Finset.mem_insert_of_mem hj),
        Finset.card_insert_of_notMem hr, pow_succ']; ring
  rw [show (fun _ : Fin k ↦ q + t • v) = (fun _ : Fin k ↦ t • v) + fun _ : Fin k ↦ q by
    ext; simp [add_comm], M.map_add_univ]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← show s.piecewise (fun _ ↦ t • v) (s.piecewise (fun _ ↦ v) (fun _ ↦ q)) =
      s.piecewise (fun _ ↦ t • v) (fun _ ↦ q) by ext j; by_cases hj : j ∈ s <;> simp [hj]]
  exact hpw s _ fun j hj ↦ s.piecewise_eq_of_mem (fun _ ↦ v) (fun _ ↦ q) hj

private lemma hasDerivAt_multilinearMap_diag_symm {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (m + 1) ↦ E) ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin (m + 1))) (x : Fin (m + 1) → E), M (x ∘ σ) = M x)
    (q v : E) :
    HasDerivAt (fun t : ℝ ↦ M (fun _ ↦ q + t • v))
      (((m + 1 : ℕ) : ℝ) * M (Fin.cons v (fun _ ↦ q))) 0 := by
  classical
  let c : Finset (Fin (m + 1)) → ℝ := fun s ↦ M (s.piecewise (fun _ ↦ v) (fun _ ↦ q))
  rw [show (fun t : ℝ ↦ M (fun _ ↦ q + t • v)) =
      fun t : ℝ ↦ ∑ s : Finset (Fin (m + 1)), t ^ s.card * c s from
    funext fun t ↦ multilinearMap_diag_add_smul M q v t]
  have hterm : ∀ s : Finset (Fin (m + 1)),
      HasDerivAt (fun t : ℝ ↦ t ^ s.card * c s) (if s.card = 1 then c s else 0) 0 := fun s ↦ by
    have hd0 := (hasDerivAt_pow s.card (0 : ℝ)).mul_const (c s)
    have hval : ((s.card : ℝ) * (0 : ℝ) ^ (s.card - 1)) * c s =
        if s.card = 1 then c s else 0 := by rcases s.card with _ | _ | r <;> simp
    exact hval ▸ hd0
  have hd := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Finset (Fin (m + 1)))))
    fun s _ ↦ hterm s
  have hsum : (∑ s : Finset (Fin (m + 1)), if s.card = 1 then c s else 0) =
      ((m + 1 : ℕ) : ℝ) * M (Fin.cons v (fun _ ↦ q)) := by
    rw [← Finset.sum_filter, show (Finset.univ : Finset (Finset (Fin (m + 1)))).filter
        (fun s ↦ s.card = 1) = Finset.univ.image fun k : Fin (m + 1) ↦ {k} by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one, Finset.mem_image]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩,
      Finset.sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h]
    have hsing : ∀ k : Fin (m + 1), c {k} = M (Fin.cons v (fun _ ↦ q)) := fun k ↦ by
      rw [← hsym (Equiv.swap 0 k) (Fin.cons v (fun _ ↦ q))]
      refine congrArg M (funext fun j ↦ ?_)
      by_cases hjk : j = k
      · subst hjk; simp
      · rw [Finset.piecewise_eq_of_notMem ({k} : Finset (Fin (m + 1))) (fun _ ↦ v) (fun _ ↦ q)
          (by simp [hjk]), Function.comp_apply]
        cases hsw : Equiv.swap 0 k j using Fin.cases with
        | zero =>
          exact absurd ((Equiv.swap 0 k).injective (hsw.trans (Equiv.swap_apply_right 0 k).symm))
            hjk
        | succ _ => rfl
    simp_rw [hsing, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact hsum ▸ hd

private lemma eq_symm_of_curryLeft_symm_and_deriv {m N : ℕ}
    (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (m + 2) ↦ Fin N → ℝ) ℝ)
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    {V : (Fin N → ℝ) → ℝ} (hdiag : ∀ h ∈ U, M (fun _ ↦ h) = V h)
    (hcurry_sym : ∀ (z : Fin N → ℝ) (ρ : Equiv.Perm (Fin (m + 1)))
      (w : Fin (m + 1) → Fin N → ℝ), M.curryLeft z (w ∘ ρ) = M.curryLeft z w)
    (hderiv : ∀ h ∈ U, ∀ i : Fin N,
      HasDerivAt (fun t : ℝ ↦ V (h + t • Pi.single i 1))
        (((m + 2 : ℕ) : ℝ) * M (Fin.cons (Pi.single i 1) (fun _ ↦ h))) 0)
    (σ : Equiv.Perm (Fin (m + 2))) (x : Fin (m + 2) → Fin N → ℝ) :
    M (x ∘ σ) = M x := by
  let Msym : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (m + 2) ↦ Fin N → ℝ) ℝ :=
    (((m + 2).factorial : ℝ)⁻¹) • ∑ τ : Equiv.Perm (Fin (m + 2)), M.domDomCongr τ
  have hMsym_perm : ∀ (ρ : Equiv.Perm (Fin (m + 2))) (z : Fin (m + 2) → Fin N → ℝ),
      Msym (z ∘ ρ) = Msym z := fun ρ z ↦ by
    simp only [Msym, smul_apply, sum_apply, MultilinearMap.domDomCongr_apply, smul_eq_mul]
    exact congrArg _ (Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun _ ↦ rfl)
  have hMsym_diag : ∀ h : Fin N → ℝ, Msym (fun _ ↦ h) = M (fun _ ↦ h) := fun h ↦ by
    have hfac : ((m + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 2).factorial_ne_zero
    simp only [Msym, smul_apply, sum_apply, MultilinearMap.domDomCongr_apply, Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hfac _
  have hcurryMsym_sym : ∀ (z : Fin N → ℝ) (ρ : Equiv.Perm (Fin (m + 1)))
      (w : Fin (m + 1) → Fin N → ℝ), Msym.curryLeft z (w ∘ ρ) = Msym.curryLeft z w :=
    fun z ρ w ↦ by
      change Msym (Fin.cons z (w ∘ ρ)) = Msym (Fin.cons z w)
      rw [cons_comp_permConsZero]; exact hMsym_perm (permConsZero ρ) (Fin.cons z w)
  have hbasis : ∀ i : Fin N, M.curryLeft (Pi.single i 1) = Msym.curryLeft (Pi.single i 1) := by
    intro i
    refine eq_of_diag_eq_on_open (hcurry_sym _) (hcurryMsym_sym _) hU hne fun h hh ↦ ?_
    let line : ℝ → Fin N → ℝ := fun t ↦ h + t • Pi.single i 1
    obtain ⟨δ, hδ, hcone⟩ := Metric.isOpen_iff.mp
      (hU.preimage (by dsimp [line]; fun_prop : Continuous line)) (0 : ℝ) (by simpa [line] using hh)
    have hev : (fun t : ℝ ↦ Msym (fun _ ↦ h + t • Pi.single i (1 : ℝ))) =ᶠ[𝓝 0]
        fun t : ℝ ↦ V (h + t • Pi.single i (1 : ℝ)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
      have htU : h + t • Pi.single i (1 : ℝ) ∈ U := hcone ht
      rw [hMsym_diag, hdiag _ htU]
    have hd_sym := hasDerivAt_multilinearMap_diag_symm Msym hMsym_perm h (Pi.single i 1)
    have hd_eq := hd_sym.unique ((hderiv h hh i).congr_of_eventuallyEq hev)
    exact mul_left_cancel₀ (by positivity : ((m + 2 : ℕ) : ℝ) ≠ 0) hd_eq.symm
  have hcurry_eq : M.curryLeft = Msym.curryLeft :=
    LinearMap.ext fun z ↦ MultilinearMap.ext fun w ↦ by
      have hz : z = ∑ i : Fin N, z i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
      conv_lhs => rw [hz]
      conv_rhs => rw [hz]
      simp only [map_sum, map_smul, sum_apply, smul_apply, hbasis]
  rw [← M.uncurry_curryLeft, hcurry_eq, Msym.uncurry_curryLeft]
  exact hMsym_perm σ x

private lemma continuous_multilinearMap_pi {n N : ℕ}
    (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n ↦ Fin N → ℝ) ℝ) : Continuous M := by
  have heq : (M : (Fin n → Fin N → ℝ) → ℝ) = fun x ↦
      ∑ r : Fin n → Fin N, (∏ k : Fin n, x k (r k)) * M (fun k ↦ Pi.single (r k) 1) := by
    ext x
    have hx : x = fun k ↦ ∑ j : Fin N, x k j • Pi.single j (1 : ℝ) :=
      funext fun k ↦ funext fun i ↦ by simp [Pi.single_apply]
    conv_lhs => rw [hx]
    rw [M.map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      simp only [M.map_smul_univ, RingHom.id_apply, smul_eq_mul]
  rw [heq]; fun_prop

end MultilinearHelpers

namespace SimplePolytopeType

/-! ### Recursive polytope mixed volume form `mixedVolForm` -/

section MixedVolForm

/-- Every realization `halfspacePolytope T.normals h` (`h ∈ T.cone`) has strictly positive
`n`-dimensional Lebesgue volume. -/
theorem volume_real_halfspacePolytope_pos {n N : ℕ} (T : SimplePolytopeType n N)
    {h : Fin N → ℝ} (hh : h ∈ T.cone) :
    0 < volume.real (halfspacePolytope T.normals h) :=
  ENNReal.toReal_pos
    (((convex_halfspacePolytope T.normals h).addHaar_pos_iff_interior_nonempty
      (μ := volume)).mpr hh.2.2).ne'
    (T.isCompact_halfspacePolytope hh).measure_lt_top.ne

/-- The canonical `n`-multilinear polytope mixed-volume functional on `(Fin N → ℝ)^n` associated
to `T : SimplePolytopeType n N`, defined recursively along facets via `facetType` and
`facetHeightMap`. -/
def mixedVolForm : ∀ {n N : ℕ}, SimplePolytopeType n N →
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin n ↦ Fin N → ℝ) ℝ
  | 0, _, _ => MultilinearMap.constOfIsEmpty (RingHom.id ℝ) _ 1
  | 1, N, _ =>
    MultilinearMap.ofSubsingleton (RingHom.id ℝ) (Fin N → ℝ) ℝ (0 : Fin 1)
      (∑ i : Fin N, LinearMap.proj i)
  | m + 2, N, T =>
    let hn : 2 ≤ m + 2 := Nat.le_add_left 2 m
    ((1 / ((m + 2 : ℕ) : ℝ)) • ∑ i : Fin N,
      (LinearMap.proj i).smulRight
        (((T.facetType hn i).mixedVolForm).compLinearMap
          fun _ : Fin (m + 1) ↦ T.facetHeightMap hn i)).uncurryLeft
termination_by n _ _ => n

@[simp, grind =]
theorem mixedVolForm_zero {N : ℕ} (T : SimplePolytopeType 0 N) (x : Fin 0 → Fin N → ℝ) :
    T.mixedVolForm x = 1 := by simp [mixedVolForm]

@[simp, grind =]
theorem mixedVolForm_one {N : ℕ} (T : SimplePolytopeType 1 N) (x : Fin 1 → Fin N → ℝ) :
    T.mixedVolForm x = ∑ i : Fin N, x 0 i := by simp [mixedVolForm]

/-- Pyramid recursion for `mixedVolForm` on `T : SimplePolytopeType (m + 2) N`. -/
theorem mixedVolForm_succ_succ {m N : ℕ} (T : SimplePolytopeType (m + 2) N)
    (x : Fin (m + 2) → Fin N → ℝ) :
    T.mixedVolForm x =
      (1 / ((m + 2 : ℕ) : ℝ)) * ∑ i : Fin N, x 0 i *
        (T.facetType (Nat.le_add_left 2 m) i).mixedVolForm
          (fun k : Fin (m + 1) ↦ T.facetHeightMap (Nat.le_add_left 2 m) i (x k.succ)) := by
  rw [mixedVolForm]
  simp only [LinearMap.uncurryLeft_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply, LinearMap.proj_apply, smul_apply, sum_apply,
    MultilinearMap.compLinearMap_apply, smul_eq_mul, Fin.tail]
  rfl

/-- Planar (`n = 2`) formula for `mixedVolForm` in terms of `edgeLengthLM`. -/
theorem mixedVolForm_two {N : ℕ} (T : SimplePolytopeType 2 N) (x : Fin 2 → Fin N → ℝ) :
    T.mixedVolForm x = (1 / 2 : ℝ) * ∑ i : Fin N, x 0 i * T.edgeLengthLM i (x 1) := by
  rw [T.mixedVolForm_succ_succ (m := 0) x, show ((0 + 2 : ℕ) : ℝ) = 2 by norm_num]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ congrArg (x 0 i * ·) ?_)
  rw [mixedVolForm_one, edgeLengthLM_apply]; rfl

/-- Dimension-general (`2 ≤ n`) pyramid recursion for `mixedVolForm` along facets. -/
theorem mixedVolForm_eq_sum_facet {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    (x : Fin n → Fin N → ℝ) :
    T.mixedVolForm x =
      (1 / (n : ℝ)) * ∑ i : Fin N, x ⟨0, by omega⟩ i *
        (T.facetType hn i).mixedVolForm
          (fun k : Fin (n - 1) ↦ T.facetHeightMap hn i (x ⟨k.val + 1, by omega⟩)) := by
  rcases n with _ | _ | m
  · omega
  · omega
  · rw [T.mixedVolForm_succ_succ x]; rfl

private theorem mixedVolForm_diag_succ_succ :
    ∀ {m N : ℕ} (T : SimplePolytopeType (m + 2) N) {h : Fin N → ℝ}, h ∈ T.cone →
      T.mixedVolForm (fun _ ↦ h) = volume.real (halfspacePolytope T.normals h)
  | 0, _, T, _, hh => by
    rw [T.mixedVolForm_two, T.volume_real_halfspacePolytope_eq_sum_facet (le_refl 2) hh,
      show ((2 : ℕ) : ℝ) = 2 by norm_num]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦
      congrArg (_ * ·) (T.edgeLengthLM_eq_volume_real i hh))
  | m + 1, _, T, _, hh => by
    let hn' : 2 ≤ m + 3 := Nat.le_add_left 2 (m + 1)
    rw [T.mixedVolForm_succ_succ, T.volume_real_halfspacePolytope_eq_sum_facet hn' hh]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ congrArg (_ * ·)
      (mixedVolForm_diag_succ_succ (T.facetType hn' i) (T.facetHeightMap_mem_cone hn' i hh)))

/-- On the realization cone `T.cone` (`2 ≤ n`), `T.mixedVolForm` evaluated on the constant tuple
`fun _ ↦ h` equals the `n`-dimensional Lebesgue volume of `halfspacePolytope T.normals h`. -/
theorem mixedVolForm_diag {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    {h : Fin N → ℝ} (hh : h ∈ T.cone) :
    T.mixedVolForm (fun _ ↦ h) = volume.real (halfspacePolytope T.normals h) := by
  rcases n with _ | _ | m
  · omega
  · omega
  · exact mixedVolForm_diag_succ_succ T hh

private lemma facet_mixedVolForm_diag {m N : ℕ} (T : SimplePolytopeType (m + 2) N) (i : Fin N)
    {h : Fin N → ℝ} (hh : h ∈ T.cone) :
    (T.facetType (Nat.le_add_left 2 m) i).mixedVolForm
        (fun _ ↦ T.facetHeightMap (Nat.le_add_left 2 m) i h) =
      volume.real (halfspacePolytope (T.facetType (Nat.le_add_left 2 m) i).normals
        (T.facetHeightMap (Nat.le_add_left 2 m) i h)) := by
  rcases m with _ | m
  · rw [mixedVolForm_one, ← T.edgeLengthLM_apply i h, T.edgeLengthLM_eq_volume_real i hh]
  · exact mixedVolForm_diag_succ_succ (T.facetType (Nat.le_add_left 2 (m + 1)) i)
      (T.facetHeightMap_mem_cone (Nat.le_add_left 2 (m + 1)) i hh)

private lemma mixedVolForm_comp_perm_step {m N : ℕ} (T : SimplePolytopeType (m + 2) N)
    (hne : T.cone.Nonempty)
    (hcurry : ∀ (z : Fin N → ℝ) (ρ : Equiv.Perm (Fin (m + 1))) (w : Fin (m + 1) → Fin N → ℝ),
      T.mixedVolForm.curryLeft z (w ∘ ρ) = T.mixedVolForm.curryLeft z w)
    (σ : Equiv.Perm (Fin (m + 2))) (x : Fin (m + 2) → Fin N → ℝ) :
    T.mixedVolForm (x ∘ σ) = T.mixedVolForm x := by
  let hn : 2 ≤ m + 2 := Nat.le_add_left 2 m
  refine eq_symm_of_curryLeft_symm_and_deriv T.mixedVolForm T.isOpen_cone hne
    (fun _ hh ↦ mixedVolForm_diag_succ_succ T hh) hcurry (fun h hh i ↦ ?_) σ x
  let y : Fin (m + 2) → Fin N → ℝ := Fin.cons (Pi.single i 1) (fun _ ↦ h)
  have hy : (fun k : Fin (m + 1) ↦ T.facetHeightMap hn i (y k.succ)) =
      fun _ ↦ T.facetHeightMap hn i h := funext fun _ ↦ rfl
  have hf : (T.facetType hn i).mixedVolForm
      (fun k : Fin (m + 1) ↦ T.facetHeightMap hn i (y k.succ)) =
      volume.real (halfspacePolytope (T.facetType hn i).normals (T.facetHeightMap hn i h)) :=
    (congrArg (T.facetType hn i).mixedVolForm hy).trans (T.facet_mixedVolForm_diag i hh)
  have hM : ((m + 2 : ℕ) : ℝ) * T.mixedVolForm y =
      volume.real (halfspacePolytope (T.facetType hn i).normals (T.facetHeightMap hn i h)) := by
    rw [T.mixedVolForm_succ_succ y, Finset.sum_eq_single i
      (fun j _ hji ↦ by simp [y, Pi.single_eq_of_ne hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), hf]
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [y, Fin.cons_zero, Pi.single_eq_same, one_mul]; field_simp [hm2]
  rw [hM]; exact T.hasDerivAt_volume_real_halfspacePolytope_update hn hh i

private theorem mixedVolForm_comp_perm_succ_succ :
    ∀ {m N : ℕ} (T : SimplePolytopeType (m + 2) N), T.cone.Nonempty →
      ∀ (σ : Equiv.Perm (Fin (m + 2))) (x : Fin (m + 2) → Fin N → ℝ),
        T.mixedVolForm (x ∘ σ) = T.mixedVolForm x
  | 0, _, T, hne, σ, x =>
    mixedVolForm_comp_perm_step T hne
      (fun _ ρ _ ↦ by rw [show ρ = 1 from Equiv.ext fun k ↦ Fin.ext (by omega)]; rfl) σ x
  | m + 1, _, T, ⟨h₀, hh₀⟩, σ, x => by
    let hn' : 2 ≤ m + 3 := Nat.le_add_left 2 (m + 1)
    refine mixedVolForm_comp_perm_step T ⟨h₀, hh₀⟩ (fun z ρ w ↦ ?_) σ x
    change T.mixedVolForm (Fin.cons z (w ∘ ρ)) = T.mixedVolForm (Fin.cons z w)
    rw [T.mixedVolForm_succ_succ, T.mixedVolForm_succ_succ]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ congrArg (z i * ·)
      (mixedVolForm_comp_perm_succ_succ (T.facetType hn' i)
        ⟨_, T.facetHeightMap_mem_cone hn' i hh₀⟩ ρ (fun k ↦ T.facetHeightMap hn' i (w k))))

/-- **Full permutation symmetry of `mixedVolForm`**: when `T.cone.Nonempty`, `T.mixedVolForm` is
symmetric in all `n` support-vector slots. -/
theorem mixedVolForm_comp_perm {n N : ℕ} (T : SimplePolytopeType n N) (hne : T.cone.Nonempty)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → Fin N → ℝ) :
    T.mixedVolForm (x ∘ σ) = T.mixedVolForm x := by
  rcases n with _ | _ | m
  · rw [show σ = 1 from Equiv.ext fun k ↦ Fin.ext (by omega)]; rfl
  · rw [show σ = 1 from Equiv.ext fun k ↦ Fin.ext (by omega)]; rfl
  · exact mixedVolForm_comp_perm_succ_succ T hne σ x

/-- `domDomCongr` invariance of `mixedVolForm` when `T.cone.Nonempty`. -/
theorem domDomCongr_mixedVolForm {n N : ℕ} (T : SimplePolytopeType n N) (hne : T.cone.Nonempty)
    (σ : Equiv.Perm (Fin n)) : T.mixedVolForm.domDomCongr σ = T.mixedVolForm := by
  ext x; exact T.mixedVolForm_comp_perm hne σ x

/-- **Algebraic polarization identity** for `T.mixedVolForm` on `(Fin N → ℝ)^n`. -/
theorem mixedVolForm_eq_alternating_sum {n N : ℕ} (T : SimplePolytopeType n N)
    (hne : T.cone.Nonempty) (x : Fin n → Fin N → ℝ) :
    T.mixedVolForm x =
      (1 / (n.factorial : ℝ)) *
        ∑ I : Finset (Fin n), (-1 : ℝ) ^ (n - I.card) * T.mixedVolForm (fun _ ↦ ∑ k ∈ I, x k) := by
  have hsum := sum_alternating_diag_add T.mixedVolForm 0 x
  simp_rw [zero_add, T.mixedVolForm_comp_perm hne _ x, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [hsum]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hfac]

private lemma sum_mem_cone_of_nonempty {n N : ℕ} {ι : Type*} (T : SimplePolytopeType n N)
    {I : Finset ι} (hI : I.Nonempty) {h : ι → Fin N → ℝ} (hh : ∀ k ∈ I, h k ∈ T.cone) :
    (∑ k ∈ I, h k) ∈ T.cone := by
  classical
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hh a (Finset.mem_singleton_self a)
  | cons a s _ _ ih =>
    rw [Finset.sum_cons]
    exact T.add_mem_cone (hh a (Finset.mem_cons_self a s))
      (ih fun k hk ↦ hh k (Finset.mem_cons_of_mem hk))

/-- **Geometric polarization identity on `T.cone`** (`2 ≤ n`): for `h : Fin n → Fin N → ℝ` with
`∀ k, h k ∈ T.cone`, `T.mixedVolForm h` equals the classical alternating-sum polarization of
polytope volume. -/
theorem mixedVolForm_eq_alternating_sum_volume {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    {h : Fin n → Fin N → ℝ} (hh : ∀ k : Fin n, h k ∈ T.cone) :
    T.mixedVolForm h =
      (1 / (n.factorial : ℝ)) *
        ∑ I : Finset (Fin n),
          (-1 : ℝ) ^ (n - I.card) * volume.real (halfspacePolytope T.normals (∑ k ∈ I, h k)) := by
  have hne : T.cone.Nonempty := ⟨h ⟨0, by omega⟩, hh ⟨0, by omega⟩⟩
  rw [T.mixedVolForm_eq_alternating_sum hne h]
  refine congrArg _ (Finset.sum_congr rfl fun I _ ↦ congrArg ((-1 : ℝ) ^ (n - I.card) * ·) ?_)
  by_cases hI : I.Nonempty
  · exact T.mixedVolForm_diag hn (T.sum_mem_cone_of_nonempty hI fun k _ ↦ hh k)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI, Finset.sum_empty]
    have hzero_set : halfspacePolytope T.normals 0 = {0} := by
      refine Set.Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ by rw [hx]; simp
      obtain ⟨J, _, w, hw, _, hx_sum⟩ := T.normalFan_complete hne x
      have hsq : ‖x‖ ^ 2 ≤ 0 := by
        rw [← real_inner_self_eq_norm_sq]
        conv_lhs => rhs; rw [hx_sum]
        rw [inner_sum]
        exact Finset.sum_nonpos fun j _ ↦ by
          rw [real_inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos (hw j) (hx j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg ‖x‖)))
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1,
      fun h0 ↦ by have := congr_fun (congrArg WithLp.ofLp h0) ⟨0, by omega⟩; norm_num at this⟩
    rw [hzero_set, Measure.real_def, measure_singleton, ENNReal.toReal_zero,
      T.mixedVolForm.map_coord_zero ⟨0, by omega⟩ rfl]

/-- **Translation invariance of `mixedVolForm`** (`2 ≤ n`): if any argument `x k` belongs to
`translationSubspace T.normals` and `T.cone.Nonempty`, then `T.mixedVolForm x = 0`. -/
theorem mixedVolForm_eq_zero_of_mem_translationSubspace {n N : ℕ} (T : SimplePolytopeType n N)
    (hn : 2 ≤ n) (hne : T.cone.Nonempty) {x : Fin n → Fin N → ℝ} {k : Fin n}
    (hk : x k ∈ translationSubspace T.normals) : T.mixedVolForm x = 0 := by
  rcases n with _ | _ | m
  · omega
  · omega
  · obtain ⟨v, hv⟩ := mem_translationSubspace_iff.mp hk
    have hxk : x k = translationVecLM T.normals v := funext fun i ↦ (hv i).symm
    let hn' : 2 ≤ m + 2 := Nat.le_add_left 2 m
    have hcurry_zero : T.mixedVolForm.curryLeft (translationVecLM T.normals v) = 0 := by
      refine eq_of_diag_eq_on_open
        (fun ρ w ↦ by
          change T.mixedVolForm (Fin.cons _ (w ∘ ρ)) = T.mixedVolForm (Fin.cons _ w)
          rw [cons_comp_permConsZero]; exact T.mixedVolForm_comp_perm hne (permConsZero ρ) _)
        (fun _ _ ↦ rfl) T.isOpen_cone hne fun h hh ↦ ?_
      have hconst : (fun t : ℝ ↦ T.mixedVolForm (fun _ ↦ h + t • translationVecLM T.normals v)) =
          fun _ : ℝ ↦ volume.real (halfspacePolytope T.normals h) := funext fun t ↦ by
        rw [show t • translationVecLM T.normals v = translationVecLM T.normals (t • v) from
          (map_smul _ t v).symm, T.mixedVolForm_diag hn' (T.add_translationVecLM_mem_cone hh _),
          halfspacePolytope_add_translationVecLM, Measure.real_def, measure_vadd,
          ← Measure.real_def]
      have hd1 := hasDerivAt_multilinearMap_diag_symm T.mixedVolForm
        (T.mixedVolForm_comp_perm hne) h (translationVecLM T.normals v)
      have hd2 : HasDerivAt
          (fun t : ℝ ↦ T.mixedVolForm (fun _ ↦ h + t • translationVecLM T.normals v)) 0 0 := by
        rw [hconst]; exact hasDerivAt_const (0 : ℝ) (volume.real (halfspacePolytope T.normals h))
      exact (mul_eq_zero.mp (hd1.unique hd2)).resolve_left (by positivity)
    rw [← T.mixedVolForm_comp_perm hne (Equiv.swap 0 k) x]
    have hcons : x ∘ Equiv.swap 0 k =
        Fin.cons (translationVecLM T.normals v) (Fin.tail (x ∘ Equiv.swap 0 k)) := by
      ext j; exact Fin.cases (by simp [hxk]) (fun _ ↦ rfl) j
    rw [hcons, ← MultilinearMap.curryLeft_apply, hcurry_zero, zero_apply]

private lemma mixedVolForm_pos_step {m N : ℕ} (T : SimplePolytopeType (m + 2) N)
    {h : Fin (m + 2) → Fin N → ℝ} (hh : ∀ k : Fin (m + 2), h k ∈ T.cone)
    (hfacet : ∀ i : Fin N, 0 < (T.facetType (Nat.le_add_left 2 m) i).mixedVolForm
      (fun k : Fin (m + 1) ↦ T.facetHeightMap (Nat.le_add_left 2 m) i (h k.succ))) :
    0 < T.mixedVolForm h := by
  let hn' : 2 ≤ m + 2 := Nat.le_add_left 2 m
  obtain ⟨p₀, hp₀⟩ := (hh 0).2.2
  let h₀' : Fin N → ℝ := h 0 + translationVecLM T.normals (-p₀)
  have hh₀'_pos : ∀ i : Fin N, 0 < h₀' i := fun i ↦ by
    have hlt := (T.mem_interior_halfspacePolytope_iff.mp hp₀) i
    change 0 < h 0 i + ⟪-p₀, T.normals i⟫; rw [inner_neg_left]; linarith
  have hshift : T.mixedVolForm h = T.mixedVolForm (Fin.cons h₀' (Fin.tail h)) := by
    have hupd : Fin.cons h₀' (Fin.tail h) =
        Function.update h 0 (h 0 + translationVecLM T.normals (-p₀)) := by
      ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
    have hzero : T.mixedVolForm (Function.update h 0 (translationVecLM T.normals (-p₀))) = 0 :=
      T.mixedVolForm_eq_zero_of_mem_translationSubspace hn' ⟨h 0, hh 0⟩ (k := 0)
        (by rw [Function.update_self]; exact LinearMap.mem_range_self _ (-p₀))
    rw [hupd, T.mixedVolForm.map_update_add, Function.update_eq_self, hzero, add_zero]
  obtain ⟨I, hI⟩ := T.vertices_nonempty
  obtain ⟨i₀, _⟩ := Finset.card_pos.mp (by rw [T.card_vertex I hI]; omega : 0 < I.card)
  rw [hshift, T.mixedVolForm_succ_succ]
  refine mul_pos (by positivity) (Finset.sum_pos (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀⟩)
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
  exact mul_pos (hh₀'_pos i) (hfacet i)

private theorem mixedVolForm_pos_succ_succ :
    ∀ {m N : ℕ} (T : SimplePolytopeType (m + 2) N) {h : Fin (m + 2) → Fin N → ℝ},
      (∀ k : Fin (m + 2), h k ∈ T.cone) → 0 < T.mixedVolForm h
  | 0, _, T, h, hh =>
    mixedVolForm_pos_step T hh fun i ↦ by
      have h1 : (fun k : Fin 1 ↦ T.facetHeightMap (le_refl 2) i (h k.succ)) =
          fun _ ↦ T.facetHeightMap (le_refl 2) i (h 1) :=
        funext fun k ↦ by have hk0 : k = 0 := Fin.ext (by omega); rw [hk0]; rfl
      rw [h1, T.facet_mixedVolForm_diag i (hh 1)]
      exact (T.facetType (le_refl 2) i).volume_real_halfspacePolytope_pos
        (T.facetHeightMap_mem_cone (le_refl 2) i (hh 1))
  | m + 1, _, T, h, hh =>
    mixedVolForm_pos_step T hh fun i ↦
      mixedVolForm_pos_succ_succ (T.facetType (Nat.le_add_left 2 (m + 1)) i) fun k ↦
        T.facetHeightMap_mem_cone (Nat.le_add_left 2 (m + 1)) i (hh k.succ)

/-- **Strict positivity of `mixedVolForm` on `T.cone`** (`2 ≤ n`): if every argument `h k` belongs
to `T.cone`, then `0 < T.mixedVolForm h`. -/
theorem mixedVolForm_pos {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    {h : Fin n → Fin N → ℝ} (hh : ∀ k : Fin n, h k ∈ T.cone) :
    0 < T.mixedVolForm h := by
  rcases n with _ | _ | m
  · omega
  · omega
  · exact mixedVolForm_pos_succ_succ T hh

end MixedVolForm

/-! ### `mixedBilinForm` and Brunn–Minkowski diagonal hyperbolicity -/

section MixedBilinForm

/-- Tuple constructor placing `x`, `y`, and the `(n - 2)`-tuple `a` into `Fin n → Fin N → ℝ`
(`2 ≤ n`). -/
def mixedBilinTuple {n N : ℕ} (hn : 2 ≤ n) (x y : Fin N → ℝ)
    (a : Fin (n - 2) → Fin N → ℝ) (k : Fin n) : Fin N → ℝ :=
  if hk0 : k.val = 0 then x else if hk1 : k.val = 1 then y else a ⟨k.val - 2, by omega⟩

theorem mixedBilinTuple_def {n N : ℕ} (hn : 2 ≤ n) (x y : Fin N → ℝ)
    (a : Fin (n - 2) → Fin N → ℝ) :
    mixedBilinTuple hn x y a = fun k : Fin n ↦
      if hk0 : k.val = 0 then x else if hk1 : k.val = 1 then y else a ⟨k.val - 2, by omega⟩ := by
  rfl

@[simp]
theorem mixedBilinTuple_zero {n N : ℕ} (hn : 2 ≤ n) (x y : Fin N → ℝ)
    (a : Fin (n - 2) → Fin N → ℝ) :
    mixedBilinTuple hn x y a ⟨0, by omega⟩ = x := by simp [mixedBilinTuple]

@[simp]
theorem mixedBilinTuple_one {n N : ℕ} (hn : 2 ≤ n) (x y : Fin N → ℝ)
    (a : Fin (n - 2) → Fin N → ℝ) :
    mixedBilinTuple hn x y a ⟨1, by omega⟩ = y := by simp [mixedBilinTuple]

theorem mixedBilinTuple_succ_succ {m N : ℕ} (x y : Fin N → ℝ) (a : Fin m → Fin N → ℝ) :
    mixedBilinTuple (Nat.le_add_left 2 m) x y a = Fin.cons x (Fin.cons y a) := by
  ext k j
  exact Fin.cases (by simp [mixedBilinTuple])
    (Fin.cases (by simp [mixedBilinTuple]) (fun _ ↦ by simp [mixedBilinTuple])) k

private lemma mixedBilinTuple_eq_update_zero {n N : ℕ} (hn : 2 ≤ n) (x y : Fin N → ℝ)
    (a : Fin (n - 2) → Fin N → ℝ) :
    mixedBilinTuple hn x y a = Function.update (mixedBilinTuple hn 0 y a) ⟨0, by omega⟩ x := by
  ext k; by_cases hk : k = ⟨0, by omega⟩
  · subst hk; simp
  · simp [hk, mixedBilinTuple, show k.val ≠ 0 from fun h0 ↦ hk (Fin.ext h0)]

private lemma mixedBilinTuple_eq_update_one {n N : ℕ} (hn : 2 ≤ n) (x y : Fin N → ℝ)
    (a : Fin (n - 2) → Fin N → ℝ) :
    mixedBilinTuple hn x y a = Function.update (mixedBilinTuple hn x 0 a) ⟨1, by omega⟩ y := by
  ext k; by_cases hk : k = ⟨1, by omega⟩
  · subst hk; simp
  · simp [hk, mixedBilinTuple, show k.val ≠ 1 from fun h1 ↦ hk (Fin.ext h1)]

/-- The polytope mixed-volume bilinear form `(x, y) ↦ V(x, y, a_1, ..., a_{n-2})` on
`Fin N → ℝ` (`2 ≤ n`). -/
def mixedBilinForm {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    (a : Fin (n - 2) → Fin N → ℝ) : LinearMap.BilinForm ℝ (Fin N → ℝ) where
  toFun x :=
    { toFun := fun y ↦ T.mixedVolForm (mixedBilinTuple hn x y a)
      map_add' := fun y₁ y₂ ↦ by
        rw [mixedBilinTuple_eq_update_one hn x (y₁ + y₂) a, mixedBilinTuple_eq_update_one hn x y₁ a,
          mixedBilinTuple_eq_update_one hn x y₂ a, T.mixedVolForm.map_update_add]
      map_smul' := fun c y ↦ by
        rw [mixedBilinTuple_eq_update_one hn x (c • y) a, mixedBilinTuple_eq_update_one hn x y a,
          T.mixedVolForm.map_update_smul, RingHom.id_apply] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    change T.mixedVolForm (mixedBilinTuple hn (x₁ + x₂) y a) =
      T.mixedVolForm (mixedBilinTuple hn x₁ y a) + T.mixedVolForm (mixedBilinTuple hn x₂ y a)
    rw [mixedBilinTuple_eq_update_zero hn (x₁ + x₂) y a, mixedBilinTuple_eq_update_zero hn x₁ y a,
      mixedBilinTuple_eq_update_zero hn x₂ y a, T.mixedVolForm.map_update_add]
  map_smul' c x := LinearMap.ext fun y ↦ by
    change T.mixedVolForm (mixedBilinTuple hn (c • x) y a) =
      c • T.mixedVolForm (mixedBilinTuple hn x y a)
    rw [mixedBilinTuple_eq_update_zero hn (c • x) y a, mixedBilinTuple_eq_update_zero hn x y a,
      T.mixedVolForm.map_update_smul, RingHom.id_apply]

theorem mixedBilinForm_def {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    (a : Fin (n - 2) → Fin N → ℝ) (x y : Fin N → ℝ) :
    T.mixedBilinForm hn a x y = T.mixedVolForm (mixedBilinTuple hn x y a) := by
  rfl

@[simp, grind =]
theorem mixedBilinForm_apply {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    (a : Fin (n - 2) → Fin N → ℝ) (x y : Fin N → ℝ) :
    T.mixedBilinForm hn a x y = T.mixedVolForm (mixedBilinTuple hn x y a) := by
  rfl

/-- Strict positivity `0 < T.mixedBilinForm hn a y y` on `T.cone`. -/
theorem mixedBilinForm_self_pos {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    {a : Fin (n - 2) → Fin N → ℝ} (ha : ∀ k : Fin (n - 2), a k ∈ T.cone)
    {y : Fin N → ℝ} (hy : y ∈ T.cone) :
    0 < T.mixedBilinForm hn a y y := by
  rw [mixedBilinForm_apply]
  refine T.mixedVolForm_pos hn fun k ↦ ?_
  dsimp only [mixedBilinTuple]; split_ifs
  · exact hy
  · exact hy
  · exact ha _

/-- When `T.cone.Nonempty`, `T.mixedBilinForm hn a` is symmetric. -/
theorem isSymm_mixedBilinForm {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    (hne : T.cone.Nonempty) (a : Fin (n - 2) → Fin N → ℝ) :
    (T.mixedBilinForm hn a).IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hswap : mixedBilinTuple hn y x a = mixedBilinTuple hn x y a ∘ Equiv.swap i₀ i₁ := by
    ext k j
    by_cases hk0 : k = i₀
    · subst hk0; simp [i₀, i₁, mixedBilinTuple]
    · by_cases hk1 : k = i₁
      · subst hk1; simp [i₀, i₁, mixedBilinTuple]
      · simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hk0 hk1, mixedBilinTuple,
          show k.val ≠ 0 from fun h0 ↦ hk0 (Fin.ext h0), show k.val ≠ 1 from fun h1 ↦ hk1
              (Fin.ext h1)]
  rw [mixedBilinForm_apply, mixedBilinForm_apply, hswap, T.mixedVolForm_comp_perm hne]

/-- `translationSubspace T.normals` lies in the kernel of `T.mixedBilinForm hn a`. -/
theorem translationSubspace_le_ker_mixedBilinForm {n N : ℕ} (T : SimplePolytopeType n N)
    (hn : 2 ≤ n) (hne : T.cone.Nonempty) (a : Fin (n - 2) → Fin N → ℝ) :
    translationSubspace T.normals ≤ (T.mixedBilinForm hn a).ker := by
  intro x hx; rw [LinearMap.mem_ker]; refine LinearMap.ext fun y ↦ ?_
  rw [LinearMap.zero_apply, mixedBilinForm_apply]
  exact T.mixedVolForm_eq_zero_of_mem_translationSubspace hn hne (k := ⟨0, by omega⟩)
    (by rw [mixedBilinTuple_zero]; exact hx)

/-- **Diagonal Brunn–Minkowski hyperbolicity**: for `2 ≤ n` and any basepoint `q ∈ T.cone`, the
diagonal bilinear form `T.mixedBilinForm hn (fun _ ↦ q)` satisfies `IsHyperbolicForm`. -/
theorem isHyperbolicForm_mixedBilinForm_const {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    {q : Fin N → ℝ} (hq : q ∈ T.cone) :
    (T.mixedBilinForm hn (fun _ ↦ q)).IsHyperbolicForm := by
  let B := T.mixedBilinForm hn (fun _ ↦ q)
  have hne : T.cone.Nonempty := ⟨q, hq⟩
  have hBsym : B.IsSymm := T.isSymm_mixedBilinForm hn hne (fun _ ↦ q)
  refine fun x y hy ↦ hBsym.mul_self_le_sq_of_nonpos_ker (φ := B q) (fun v hv ↦ ?_) hy
  have hqv : B v q = 0 := (hBsym.eq v q).trans hv
  let V₀ : ℝ := volume.real (halfspacePolytope T.normals q)
  have hV₀_pos : 0 < V₀ := T.volume_real_halfspacePolytope_pos hq
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  classical
  have hcard1 : ∀ s : Finset (Fin n), s.card = 1 →
      T.mixedVolForm (s.piecewise (fun _ ↦ v) (fun _ ↦ q)) = B v q := fun s hs ↦ by
    obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hs
    rw [← T.mixedVolForm_comp_perm hne (Equiv.swap i₀ k)]
    dsimp only [B, mixedBilinForm_apply]
    refine congrArg T.mixedVolForm (funext fun j ↦ ?_)
    by_cases hj0 : j = i₀
    · subst hj0; simp [i₀]
    · have hj0_val : j.val ≠ 0 := fun h0 ↦ hj0 (Fin.ext h0)
      have hmb : mixedBilinTuple hn v q (fun _ ↦ q) j = q := by
        dsimp only [mixedBilinTuple]; split_ifs with h0
        · exact absurd h0 hj0_val
        · rfl
        · rfl
      rw [hmb, Function.comp_apply]
      by_cases hjk : j = k
      · subst hjk
        rw [Equiv.swap_apply_right, Finset.piecewise_eq_of_notMem ({j} : Finset (Fin n))
          (fun _ ↦ v) (fun _ ↦ q) (by simp [Ne.symm hj0])]
      · rw [Equiv.swap_apply_of_ne_of_ne hj0 hjk, Finset.piecewise_eq_of_notMem
          ({k} : Finset (Fin n)) (fun _ ↦ v) (fun _ ↦ q) (by simp [hjk])]
  have hcard2 : ∀ s : Finset (Fin n), s.card = 2 →
      T.mixedVolForm (s.piecewise (fun _ ↦ v) (fun _ ↦ q)) = B v v := fun s hs ↦ by
    obtain ⟨k₁, k₂, hk₁₂, rfl⟩ := Finset.card_eq_two.mp hs
    let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i₀ k₁
    let k₂' : Fin n := σ₁.symm k₂
    have hk₂'_ne : k₂' ≠ i₀ := fun heq ↦ hk₁₂
      (((Equiv.symm_apply_eq σ₁).mp heq).trans (Equiv.swap_apply_left i₀ k₁)).symm
    let σ : Equiv.Perm (Fin n) := (Equiv.swap i₁ k₂').trans σ₁
    have hσ0 : σ i₀ = k₁ := by simp [σ, σ₁, Equiv.swap_apply_of_ne_of_ne hne01 hk₂'_ne.symm]
    have hσ1 : σ i₁ = k₂ := by simp [σ, k₂']
    rw [← T.mixedVolForm_comp_perm hne σ]
    dsimp only [B, mixedBilinForm_apply]
    refine congrArg T.mixedVolForm (funext fun j ↦ ?_)
    by_cases hj0 : j = i₀
    · subst hj0; simp [hσ0, i₀]
    · by_cases hj1 : j = i₁
      · subst hj1; simp [hσ1, i₁]
      · have hnot1 : σ j ≠ k₁ := fun heq ↦ hj0 (σ.injective (heq.trans hσ0.symm))
        have hnot2 : σ j ≠ k₂ := fun heq ↦ hj1 (σ.injective (heq.trans hσ1.symm))
        rw [Function.comp_apply, Finset.piecewise_eq_of_notMem _ (fun _ ↦ v) (fun _ ↦ q)
          (by simp [hnot1, hnot2])]
        simp [mixedBilinTuple, show j.val ≠ 0 from fun h0 ↦ hj0 (Fin.ext h0),
          show j.val ≠ 1 from fun h1 ↦ hj1 (Fin.ext h1)]
  let S₂ : Finset (Finset (Fin n)) := Finset.univ.filter fun s ↦ s.card = 2
  let S₃ : Finset (Finset (Fin n)) := Finset.univ.filter fun s ↦ 3 ≤ s.card
  have hS₂_pos : 0 < (S₂.card : ℝ) := Nat.cast_pos.mpr <| Finset.card_pos.mpr
    ⟨{i₀, i₁}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hne01⟩⟩
  let R : ℝ → ℝ := fun t ↦
    ∑ s ∈ S₃, t ^ (s.card - 3) * T.mixedVolForm (s.piecewise (fun _ ↦ v) (fun _ ↦ q))
  have hexp : ∀ t : ℝ, T.mixedVolForm (fun _ ↦ q + t • v) =
      V₀ + (S₂.card : ℝ) * B v v * t ^ 2 + t ^ 3 * R t := fun t ↦ by
    rw [multilinearMap_diag_add_smul]
    let f : Finset (Fin n) → ℝ := fun s ↦
      t ^ s.card * T.mixedVolForm (s.piecewise (fun _ ↦ v) (fun _ ↦ q))
    have hsplit : ∑ s : Finset (Fin n), f s =
        (∑ s ∈ Finset.univ.filter (fun s ↦ s.card = 0), f s) +
        (∑ s ∈ Finset.univ.filter (fun s ↦ s.card = 1), f s) +
        (∑ s ∈ S₂, f s) + (∑ s ∈ S₃, f s) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Finset (Fin n) ↦ 3 ≤ s.card)]
      have hle2 : (Finset.univ : Finset (Finset (Fin n))).filter (fun s ↦ ¬ 3 ≤ s.card) =
          (Finset.univ.filter (fun s ↦ s.card = 0) ∪
            Finset.univ.filter (fun s ↦ s.card = 1)) ∪ S₂ := by
        ext s; simp only [S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hle2, Finset.sum_union (Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
          simp only [S₂, Finset.mem_union, Finset.mem_filter] at hs1 hs2; omega),
        Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega)]
      dsimp only [S₃]; ring
    have h0 : ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = 0), f s = V₀ := by
      rw [show (Finset.univ : Finset (Finset (Fin n))).filter (fun s ↦ s.card = 0) = {∅} by
        ext s; simp, Finset.sum_singleton]
      simp [f, V₀, T.mixedVolForm_diag hn hq]
    have h1 : ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = 1), f s = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by simp [f, hcard1 s (Finset.mem_filter.mp hs).2, hqv]
    have h2' : ∀ s ∈ S₂, f s = t ^ 2 * B v v := fun s hs ↦ by
      have hc2 := (Finset.mem_filter.mp hs).2; simp [f, hc2, hcard2 s hc2]
    have h2 : ∑ s ∈ S₂, f s = (S₂.card : ℝ) * B v v * t ^ 2 := by
      rw [Finset.sum_congr rfl h2', Finset.sum_const, nsmul_eq_mul]; ring
    have h3 : ∑ s ∈ S₃, f s = t ^ 3 * R t := by
      dsimp only [R]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hc3 : 3 ≤ s.card := (Finset.mem_filter.mp hs).2
      dsimp only [f]; rw [← mul_assoc, ← pow_add, show 3 + (s.card - 3) = s.card by omega]
    change ∑ s : Finset (Fin n), f s = _
    rw [hsplit, h0, h1, h2, h3]; ring
  let line : ℝ → Fin N → ℝ := fun s ↦ q + s • v
  obtain ⟨δ, hδ, hδ_cone⟩ := Metric.isOpen_iff.mp
    (T.isOpen_cone.preimage (by dsimp [line]; fun_prop : Continuous line)) (0 : ℝ)
    (by simpa [line] using hq)
  let c₂ : ℝ := (S₂.card : ℝ) * B v v
  let G : ℝ → ℝ := fun t ↦
    2 * V₀ * c₂ + t * (c₂ ^ 2 * t + V₀ * (R t - R (-t)) + c₂ * t ^ 2 * (R t - R (-t)) -
      t ^ 3 * R t * R (-t))
  have hG_le : ∀ t ∈ Set.Ioo (0 : ℝ) δ, G t ≤ 0 := by
    intro t ⟨ht0, htδ⟩
    have hp : q + t • v ∈ T.cone :=
      hδ_cone (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htδ)
    have hm : q + (-t) • v ∈ T.cone :=
      hδ_cone (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht0]; exact htδ)
    let A := halfspacePolytope T.normals (q + t • v)
    let Bset := halfspacePolytope T.normals (q + (-t) • v)
    let C := halfspacePolytope T.normals q
    have hmid : (1 - (1 / 2 : ℝ)) • A + (1 / 2 : ℝ) • Bset = C := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        ← T.halfspacePolytope_smul_add_smul hp hm (by norm_num) (by norm_num)]
      congr 1; ext i; simp; ring
    have hBM := TauCeti.volume_rpow_mul_volume_rpow_le (A := A) (B := Bset)
      (isClosed_halfspacePolytope T.normals (q + (-t) • v)).measurableSet.nullMeasurableSet
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [hmid, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hBM
    have hsq_enn : volume A * volume Bset ≤ volume C * volume C := by
      calc volume A * volume Bset
          = (volume A ^ (1 / 2 : ℝ) * volume A ^ (1 / 2 : ℝ)) *
              (volume Bset ^ (1 / 2 : ℝ) * volume Bset ^ (1 / 2 : ℝ)) := by
            simp_rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num : (0 : ℝ) ≤ 1 / 2), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
              ENNReal.rpow_one]
        _ = (volume A ^ (1 / 2 : ℝ) * volume Bset ^ (1 / 2 : ℝ)) *
              (volume A ^ (1 / 2 : ℝ) * volume Bset ^ (1 / 2 : ℝ)) := by ring
        _ ≤ volume C * volume C := mul_le_mul' hBM hBM
    have hC_fin : volume C * volume C ≠ ∞ := ENNReal.mul_ne_top
      (T.isCompact_halfspacePolytope hq).measure_lt_top.ne
      (T.isCompact_halfspacePolytope hq).measure_lt_top.ne
    have hreal := ENNReal.toReal_mono hC_fin hsq_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
      ← Measure.real_def, show volume.real A = V₀ + c₂ * t ^ 2 + t ^ 3 * R t by
        rw [← T.mixedVolForm_diag hn hp, hexp t],
      show volume.real Bset = V₀ + c₂ * t ^ 2 - t ^ 3 * R (-t) by
        rw [← T.mixedVolForm_diag hn hm, hexp (-t)]; ring,
      show volume.real C = V₀ from rfl] at hreal
    have hid : (V₀ + c₂ * t ^ 2 + t ^ 3 * R t) * (V₀ + c₂ * t ^ 2 - t ^ 3 * R (-t)) - V₀ * V₀ =
        t ^ 2 * G t := by dsimp [G]; ring
    exact nonpos_of_mul_nonpos_right (by linarith) (sq_pos_of_pos ht0)
  have hG_cont : Continuous G := by dsimp [G, R]; fun_prop
  have hlim : Tendsto G (𝓝[>] 0) (𝓝 (2 * V₀ * c₂)) := by
    simpa [G] using (hG_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have h2_le : 2 * V₀ * c₂ ≤ 0 :=
    le_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) hG_le)
  exact nonpos_of_mul_nonpos_right (by dsimp [c₂] at h2_le; linarith)
    (by positivity : 0 < 2 * V₀ * (S₂.card : ℝ))

end MixedBilinForm

/-! ### Inductive radical characterization and Aleksandrov–Fenchel hyperbolicity -/

section InductiveHyperbolicity

private theorem ker_and_isHyperbolicForm_succ_succ :
    ∀ {m N : ℕ} (T : SimplePolytopeType (m + 2) N), T.cone.Nonempty →
      ∀ {a : Fin m → Fin N → ℝ}, (∀ k : Fin m, a k ∈ T.cone) →
        (T.mixedBilinForm (Nat.le_add_left 2 m) a).ker = translationSubspace T.normals ∧
          (T.mixedBilinForm (Nat.le_add_left 2 m) a).IsHyperbolicForm
  | 0, N, T, hne, a, _ => by
    let hn : 2 ≤ 2 := le_refl 2
    obtain ⟨q, hq⟩ := hne
    have ha_eq : a = fun _ ↦ q := funext fun k ↦ Fin.elim0 k
    refine ⟨le_antisymm ?_ (T.translationSubspace_le_ker_mixedBilinForm hn ⟨q, hq⟩ a),
      ha_eq ▸ T.isHyperbolicForm_mixedBilinForm_const hn hq⟩
    intro x hx
    have hsym := T.isSymm_mixedBilinForm hn ⟨q, hq⟩ a
    refine T.mem_translationSubspace_of_forall_edgeLengthLM ⟨q, hq⟩ fun i ↦ ?_
    have h0 : T.mixedBilinForm hn a (Pi.single i 1) x = 0 :=
      (hsym.eq (Pi.single i 1) x).trans (LinearMap.congr_fun hx (Pi.single i 1))
    rw [mixedBilinForm_apply, mixedBilinTuple_succ_succ, T.mixedVolForm_two,
      Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)] at h0
    have h1 : (Fin.cons (Pi.single i (1 : ℝ)) (Fin.cons x a) : Fin 2 → Fin N → ℝ) 1 = x := rfl
    have h2 : (Fin.cons (Pi.single i (1 : ℝ)) (Fin.cons x a) : Fin 2 → Fin N → ℝ) 0 i = 1 := by
      simp
    rw [h1, h2, one_mul] at h0; linarith
  | m + 1, N, T, hne, a, ha => by
    let hn : 2 ≤ m + 3 := Nat.le_add_left 2 (m + 1)
    let hn_f : 2 ≤ m + 2 := Nat.le_add_left 2 m
    let i₂ : Fin (m + 3) := ⟨2, by omega⟩
    have hker_of_cone : ∀ b : Fin (m + 1) → Fin N → ℝ, (∀ k, b k ∈ T.cone) →
        (T.mixedBilinForm hn b).ker = translationSubspace T.normals := by
      intro b hb
      refine le_antisymm ?_ (T.translationSubspace_le_ker_mixedBilinForm hn hne b)
      intro x hx
      obtain ⟨p₀, hp₀⟩ := (hb 0).2.2
      let b₀' : Fin N → ℝ := b 0 + translationVecLM T.normals (-p₀)
      have hb₀'_cone : b₀' ∈ T.cone := T.add_translationVecLM_mem_cone (hb 0) (-p₀)
      have hb₀'_pos : ∀ i : Fin N, 0 < b₀' i := fun i ↦ by
        have hlt := (T.mem_interior_halfspacePolytope_iff.mp hp₀) i
        change 0 < b 0 i + ⟪-p₀, T.normals i⟫; rw [inner_neg_left]; linarith
      let b' : Fin (m + 1) → Fin N → ℝ := Fin.cons b₀' (Fin.tail b)
      have hb'_eq : T.mixedBilinForm hn b' = T.mixedBilinForm hn b := by
        refine LinearMap.ext fun u ↦ LinearMap.ext fun w ↦ ?_
        rw [mixedBilinForm_apply, mixedBilinForm_apply, mixedBilinTuple_succ_succ,
          mixedBilinTuple_succ_succ]
        let f : Fin (m + 3) → Fin N → ℝ := Fin.cons u (Fin.cons w b)
        have hupd : (Fin.cons u (Fin.cons w b') : Fin (m + 3) → Fin N → ℝ) =
            Function.update f i₂ (f i₂ + translationVecLM T.normals (-p₀)) := by
          ext j; refine Fin.cases (by simp [f, i₂]) (Fin.cases (by simp [f, i₂])
            (Fin.cases rfl fun r ↦ ?_)) j
          have hr2 : (r.succ.succ.succ : Fin (m + 3)) ≠ i₂ := fun h ↦ by
            have := congrArg Fin.val h; dsimp [i₂] at this; omega
          rw [Function.update_of_ne hr2]; rfl
        have hz : T.mixedVolForm (Function.update f i₂ (translationVecLM T.normals (-p₀))) = 0 :=
          T.mixedVolForm_eq_zero_of_mem_translationSubspace hn hne (k := i₂)
            (by rw [Function.update_self]; exact LinearMap.mem_range_self _ (-p₀))
        rw [hupd, T.mixedVolForm.map_update_add, Function.update_eq_self, hz, add_zero]
      have hsym' := T.isSymm_mixedBilinForm hn hne b'
      let Bfacet : ∀ i : Fin N, LinearMap.BilinForm ℝ (Fin (T.neighborCount i) → ℝ) :=
        fun i ↦ (T.facetType hn i).mixedBilinForm hn_f
          (fun r : Fin m ↦ T.facetHeightMap hn i (b r.succ))
      have hexp_bilin : ∀ u w : Fin N → ℝ,
          T.mixedBilinForm hn b' u w =
            (1 / ((m + 3 : ℕ) : ℝ)) * ∑ i : Fin N,
              u i * Bfacet i (T.facetHeightMap hn i w) (T.facetHeightMap hn i b₀') := fun u w ↦ by
        rw [mixedBilinForm_apply, mixedBilinTuple_succ_succ, T.mixedVolForm_succ_succ]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Fin.cons_zero, Fin.cons_succ, Bfacet, mixedBilinForm_apply,
          mixedBilinTuple_succ_succ]
        congr 2; ext k; exact Fin.cases rfl (Fin.cases rfl fun _ ↦ rfl) k
      have horth_i : ∀ i : Fin N,
          Bfacet i (T.facetHeightMap hn i x) (T.facetHeightMap hn i b₀') = 0 := fun i ↦ by
        have h0 : T.mixedBilinForm hn b' (Pi.single i 1) x = 0 := by
          rw [hsym'.eq, hb'_eq]; exact LinearMap.congr_fun hx (Pi.single i 1)
        rw [hexp_bilin (Pi.single i 1) x, Finset.sum_eq_single i
          (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)] at h0
        simp only [Pi.single_eq_same, one_mul] at h0
        exact (mul_eq_zero.mp h0).resolve_left (by positivity)
      have hself_sum : ∑ i : Fin N,
          b₀' i * Bfacet i (T.facetHeightMap hn i x) (T.facetHeightMap hn i x) = 0 := by
        have hxx : T.mixedBilinForm hn b' x x = 0 := by rw [hb'_eq]; exact LinearMap.congr_fun hx x
        rw [mixedBilinForm_apply, mixedBilinTuple_succ_succ] at hxx
        let tup : Fin (m + 3) → Fin N → ℝ := Fin.cons b₀' (Fin.cons x (Fin.cons x (Fin.tail b)))
        have hswap : (Fin.cons x (Fin.cons x b') : Fin (m + 3) → Fin N → ℝ) =
            tup ∘ Equiv.swap (0 : Fin (m + 3)) i₂ := by
          ext j; refine Fin.cases rfl (Fin.cases ?_ (Fin.cases rfl fun r ↦ ?_)) j
          · have h10 : (1 : Fin (m + 3)) ≠ 0 := by simp
            have h12 : (1 : Fin (m + 3)) ≠ i₂ := fun h ↦ by
              have := congrArg Fin.val h; simp [i₂] at this
            change x _ = tup (Equiv.swap 0 i₂ 1) _
            rw [Equiv.swap_apply_of_ne_of_ne h10 h12]; rfl
          · have hr0 : (r.succ.succ.succ : Fin (m + 3)) ≠ 0 := by simp
            have hr2 : (r.succ.succ.succ : Fin (m + 3)) ≠ i₂ := fun h ↦ by
              have := congrArg Fin.val h; dsimp [i₂] at this; omega
            change Fin.tail b r _ = tup (Equiv.swap 0 i₂ r.succ.succ.succ) _
            rw [Equiv.swap_apply_of_ne_of_ne hr0 hr2]; rfl
        rw [hswap, T.mixedVolForm_comp_perm hne, T.mixedVolForm_succ_succ] at hxx
        have hexp2 : ∑ i : Fin N, tup 0 i *
            (T.facetType hn i).mixedVolForm
              (fun k : Fin (m + 2) ↦ T.facetHeightMap hn i (tup k.succ)) =
            ∑ i : Fin N, b₀' i *
              Bfacet i (T.facetHeightMap hn i x) (T.facetHeightMap hn i x) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [show tup 0 i = b₀' i from rfl]; congr 1
          simp only [Bfacet, mixedBilinForm_apply, mixedBilinTuple_succ_succ]
          exact congrArg _ (funext fun k ↦ Fin.cases rfl (Fin.cases rfl fun _ ↦ rfl) k)
        rw [hexp2] at hxx
        exact (mul_eq_zero.mp hxx).resolve_left (by positivity)
      have hih : ∀ i : Fin N,
          (Bfacet i).ker = translationSubspace (T.facetType hn i).normals ∧
            (Bfacet i).IsHyperbolicForm := fun i ↦
        ker_and_isHyperbolicForm_succ_succ (T.facetType hn i)
          ⟨_, T.facetHeightMap_mem_cone hn i hb₀'_cone⟩
          fun r ↦ T.facetHeightMap_mem_cone hn i (hb r.succ)
      have hz_pos : ∀ i : Fin N,
          0 < Bfacet i (T.facetHeightMap hn i b₀') (T.facetHeightMap hn i b₀') := fun i ↦
        (T.facetType hn i).mixedBilinForm_self_pos hn_f
          (fun r ↦ T.facetHeightMap_mem_cone hn i (hb r.succ))
          (T.facetHeightMap_mem_cone hn i hb₀'_cone)
      have hnonpos_i : ∀ i : Fin N, ∀ w : Fin (T.neighborCount i) → ℝ,
          Bfacet i w (T.facetHeightMap hn i b₀') = 0 → Bfacet i w w ≤ 0 := fun i w hw ↦ by
        have hle := (hih i).2 w (T.facetHeightMap hn i b₀') (hz_pos i).le
        rw [hw, zero_pow two_ne_zero] at hle
        exact nonpos_of_mul_nonpos_left hle (hz_pos i)
      have hterm_zero : ∀ i : Fin N,
          Bfacet i (T.facetHeightMap hn i x) (T.facetHeightMap hn i x) = 0 := by
        have hsum_neg : ∑ i : Fin N,
            -(b₀' i * Bfacet i (T.facetHeightMap hn i x) (T.facetHeightMap hn i x)) = 0 := by
          rw [Finset.sum_neg_distrib, hself_sum, neg_zero]
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ neg_nonneg.mpr
          (mul_nonpos_of_nonneg_of_nonpos (hb₀'_pos i).le (hnonpos_i i _ (horth_i i)))).mp hsum_neg
        exact fun i ↦ (mul_eq_zero.mp (neg_eq_zero.mp (hall i (Finset.mem_univ i)))).resolve_left
          (hb₀'_pos i).ne'
      refine T.mem_translationSubspace_of_forall_facetHeightMap (by omega) hne fun i ↦ ?_
      rw [← (hih i).1, LinearMap.mem_ker]
      refine LinearMap.ext fun y' ↦ ?_
      have hsym_i : (Bfacet i).IsSymm := (T.facetType hn i).isSymm_mixedBilinForm hn_f
        ⟨_, T.facetHeightMap_mem_cone hn i hb₀'_cone⟩
        (fun r : Fin m ↦ T.facetHeightMap hn i (b r.succ))
      exact hsym_i.eq_zero_of_nonpos_ker_of_self_eq_zero (hz_pos i) (hnonpos_i i)
        (horth_i i) (hterm_zero i) y'
    have hker_a := hker_of_cone a ha
    refine ⟨hker_a, ?_⟩
    let q : Fin N → ℝ := a 0
    have hq : q ∈ T.cone := ha 0
    let aPath : ℝ → Fin (m + 1) → Fin N → ℝ := fun t k ↦ (1 - t) • q + t • a k
    have haPath_cone : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin (m + 1), aPath t k ∈ T.cone :=
      fun t ⟨ht0, ht1⟩ k ↦ T.convex_cone hq (ha k) (by linarith) ht0 (by ring)
    let S : Submodule ℝ (Fin N → ℝ) := translationSubspace T.normals
    obtain ⟨W, hcompl⟩ := S.exists_isCompl
    let Bpath : ℝ → LinearMap.BilinForm ℝ W := fun t ↦ (T.mixedBilinForm hn (aPath t)).restrict W
    let Qpath : ℝ → _root_.QuadraticForm ℝ W := fun t ↦ (Bpath t).toQuadraticMap
    have hcont : Continuous fun p : ℝ × W ↦ Qpath p.1 p.2 := by
      rw [show (fun p : ℝ × W ↦ Qpath p.1 p.2) = fun p : ℝ × W ↦
        T.mixedVolForm (mixedBilinTuple hn p.2.val p.2.val (aPath p.1)) from rfl]
      refine (continuous_multilinearMap_pi T.mixedVolForm).comp (continuous_pi fun k ↦ ?_)
      dsimp only [mixedBilinTuple]; split_ifs
      · exact continuous_subtypeVal.comp continuous_snd
      · exact continuous_subtypeVal.comp continuous_snd
      · dsimp only [aPath]; fun_prop
    have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    have hnondeg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Qpath t).Nondegenerate := fun t ht ↦ by
      have hrad_t : (T.mixedBilinForm hn (aPath t)).toQuadraticMap.radical = S := by
        rw [LinearMap.BilinForm.radical_toQuadraticMap _
          (T.isSymm_mixedBilinForm hn hne (aPath t))]
        exact hker_of_cone (aPath t) (haPath_cone t ht)
      exact QuadraticMap.nondegenerate_restrict_of_isCompl_radical
        (T.mixedBilinForm hn (aPath t)).toQuadraticMap (hrad_t ▸ hcompl)
    have hsig_eq := QuadraticForm.sigPos_eq_of_continuous_nondegenerate_Icc hcont hnondeg
    have hhyp0_W : (Bpath 0).IsHyperbolicForm := by
      dsimp only [Bpath]; rw [show aPath 0 = fun _ ↦ q by ext k i; simp [aPath]]
      exact (T.isHyperbolicForm_mixedBilinForm_const hn hq).restrict W
    have hsig0_le : _root_.sigPos (Qpath 0) ≤ 1 :=
      ((T.isSymm_mixedBilinForm hn hne (aPath 0)).restrict
        W).sigPos_toQuadraticMap_le_one_iff_isHyperbolicForm.mpr hhyp0_W
    have hhyp1_W : (Bpath 1).IsHyperbolicForm :=
      ((T.isSymm_mixedBilinForm hn hne (aPath 1)).restrict
        W).sigPos_toQuadraticMap_le_one_iff_isHyperbolicForm.mp (hsig_eq ▸ hsig0_le)
    rw [show Bpath 1 = (T.mixedBilinForm hn a).restrict W by
      simp [Bpath, show aPath 1 = a by ext k i; simp [aPath]]] at hhyp1_W
    let projW : (Fin N → ℝ) →ₗ[ℝ] W := Submodule.projectionOnto W S hcompl.symm
    have hcomp_eq :
        T.mixedBilinForm hn a = ((T.mixedBilinForm hn a).restrict W).comp projW projW := by
      have hsym_a := T.isSymm_mixedBilinForm hn hne a
      refine LinearMap.ext fun u ↦ LinearMap.ext fun w ↦ ?_
      let su : Fin N → ℝ := (Submodule.projectionOnto S W hcompl u : Fin N → ℝ)
      let sw : Fin N → ℝ := (Submodule.projectionOnto S W hcompl w : Fin N → ℝ)
      have hu_dec : u = (projW u : Fin N → ℝ) + su := by
        simpa [projW, su, add_comm] using
          (LinearMap.congr_fun (Submodule.subtype_comp_projectionOnto_add_eq_id hcompl) u).symm
      have hw_dec : w = (projW w : Fin N → ℝ) + sw := by
        simpa [projW, sw, add_comm] using
          (LinearMap.congr_fun (Submodule.subtype_comp_projectionOnto_add_eq_id hcompl) w).symm
      have h1 : T.mixedBilinForm hn a su w = 0 :=
        LinearMap.congr_fun (hker_a.symm.le (Submodule.projectionOnto S W hcompl u).property) w
      have h2 : T.mixedBilinForm hn a (projW u) sw = 0 := (hsym_a.eq _ _).trans
        (LinearMap.congr_fun (hker_a.symm.le (Submodule.projectionOnto S W hcompl w).property)
            (projW u))
      conv_lhs => rw [hu_dec]
      rw [map_add, LinearMap.add_apply, h1, add_zero]
      conv_lhs => rw [hw_dec]
      rw [map_add, h2, add_zero]; rfl
    rw [hcomp_eq]; exact hhyp1_W.comp projW

/-- **Radical of the polytope mixed bilinear form**: for `2 ≤ n`, `T.cone.Nonempty`, and
`a : Fin (n - 2) → Fin N → ℝ` with `∀ k, a k ∈ T.cone`, the kernel of `T.mixedBilinForm hn a`
equals `translationSubspace T.normals`. -/
theorem ker_mixedBilinForm_eq_translationSubspace {n N : ℕ} (T : SimplePolytopeType n N)
    (hn : 2 ≤ n) (hne : T.cone.Nonempty) {a : Fin (n - 2) → Fin N → ℝ}
    (ha : ∀ k : Fin (n - 2), a k ∈ T.cone) :
    (T.mixedBilinForm hn a).ker = translationSubspace T.normals := by
  rcases n with _ | _ | m
  · omega
  · omega
  · exact (ker_and_isHyperbolicForm_succ_succ T hne ha).1

/-- Pointwise radical characterization for `T.mixedBilinForm hn a`: a support vector `x` is
orthogonal to all `y : Fin N → ℝ` under `T.mixedBilinForm hn a` if and only if
`x ∈ translationSubspace T.normals`. -/
theorem forall_mixedBilinForm_eq_zero_iff {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    (hne : T.cone.Nonempty) {a : Fin (n - 2) → Fin N → ℝ}
    (ha : ∀ k : Fin (n - 2), a k ∈ T.cone) {x : Fin N → ℝ} :
    (∀ y : Fin N → ℝ, T.mixedBilinForm hn a x y = 0) ↔ x ∈ translationSubspace T.normals := by
  rw [← T.ker_mixedBilinForm_eq_translationSubspace hn hne ha, LinearMap.mem_ker,
    LinearMap.ext_iff]; rfl

/-- **Simple-Polytope Aleksandrov–Fenchel Hyperbolicity Theorem**: for `2 ≤ n`, `T.cone.Nonempty`,
and any cone tuple `a : Fin (n - 2) → Fin N → ℝ` with `∀ k, a k ∈ T.cone`, the bilinear form
`T.mixedBilinForm hn a` on `Fin N → ℝ` satisfies `LinearMap.BilinForm.IsHyperbolicForm`. -/
theorem isHyperbolicForm_mixedBilinForm {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    (hne : T.cone.Nonempty) {a : Fin (n - 2) → Fin N → ℝ}
    (ha : ∀ k : Fin (n - 2), a k ∈ T.cone) :
    (T.mixedBilinForm hn a).IsHyperbolicForm := by
  rcases n with _ | _ | m
  · omega
  · omega
  · exact (ker_and_isHyperbolicForm_succ_succ T hne ha).2

/-- **Simple-Polytope Aleksandrov–Fenchel Inequality**: for `2 ≤ n`, any `x : Fin N → ℝ`, any
`y ∈ T.cone`, and any `a : Fin (n - 2) → Fin N → ℝ` with `∀ k, a k ∈ T.cone`,
`V(x, x, a) * V(y, y, a) ≤ V(x, y, a) ^ 2`. -/
theorem mixedBilinForm_mul_self_le_sq_of_mem_cone {n N : ℕ} (T : SimplePolytopeType n N)
    (hn : 2 ≤ n) {a : Fin (n - 2) → Fin N → ℝ} (ha : ∀ k : Fin (n - 2), a k ∈ T.cone)
    (x : Fin N → ℝ) {y : Fin N → ℝ} (hy : y ∈ T.cone) :
    T.mixedBilinForm hn a x x * T.mixedBilinForm hn a y y ≤
      (T.mixedBilinForm hn a x y) ^ 2 :=
  T.isHyperbolicForm_mixedBilinForm hn ⟨y, hy⟩ ha x y (T.mixedBilinForm_self_pos hn ha hy).le

/-- Every mixed bilinear form `T.mixedBilinForm hn a` (`T.cone.Nonempty`, `∀ k, a k ∈ T.cone`) has
positive index of inertia equal to `1`. -/
theorem sigPos_mixedBilinForm_eq_one {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    (hne : T.cone.Nonempty) {a : Fin (n - 2) → Fin N → ℝ}
    (ha : ∀ k : Fin (n - 2), a k ∈ T.cone) :
    _root_.sigPos (T.mixedBilinForm hn a).toQuadraticMap = 1 := by
  have hle : _root_.sigPos (T.mixedBilinForm hn a).toQuadraticMap ≤ 1 :=
    (T.isSymm_mixedBilinForm hn hne a).sigPos_toQuadraticMap_le_one_iff_isHyperbolicForm.mpr
      (T.isHyperbolicForm_mixedBilinForm hn hne ha)
  obtain ⟨q, hq⟩ := hne
  have hqq : 0 < T.mixedBilinForm hn a q q := T.mixedBilinForm_self_pos hn ha hq
  have hq_ne : q ≠ 0 := fun h0 ↦ by simp [h0] at hqq
  have hposDef : ((T.mixedBilinForm hn a).toQuadraticMap.restrict (ℝ ∙ q)).PosDef := by
    rintro ⟨v, hv⟩ hv0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hc : c ≠ 0 := fun h0 ↦ hv0 (by simp [h0])
    change 0 < T.mixedBilinForm hn a (c • q) (c • q)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    nlinarith [mul_self_pos.mpr hc]
  have hge : 1 ≤ _root_.sigPos (T.mixedBilinForm hn a).toQuadraticMap := by
    rw [← finrank_span_singleton (K := ℝ) hq_ne]
    exact le_sigPos_of_posDef (T.mixedBilinForm hn a).toQuadraticMap hposDef
  omega

end InductiveHyperbolicity

end SimplePolytopeType

/-! ### Concrete `[Nontrivial]` witnesses on `squareSimplePolytopeType` -/

section SquareWitnesses

private lemma squareSimplePolytopeType_edgeLengthLM_apply (h : Fin 4 → ℝ) :
    squareSimplePolytopeType.edgeLengthLM 0 h = h 2 + h 3 ∧
    squareSimplePolytopeType.edgeLengthLM 1 h = h 2 + h 3 ∧
    squareSimplePolytopeType.edgeLengthLM 2 h = h 0 + h 1 ∧
    squareSimplePolytopeType.edgeLengthLM 3 h = h 0 + h 1 := by
  have hsn0 : squareNormals 0 = EuclideanSpace.single (0 : Fin 2) 1 := rfl
  have hsn1 : squareNormals 1 = -EuclideanSpace.single (0 : Fin 2) 1 := rfl
  have hsn2 : squareNormals 2 = EuclideanSpace.single (1 : Fin 2) 1 := rfl
  have hsn3 : squareNormals 3 = -EuclideanSpace.single (1 : Fin 2) 1 := rfl
  have horth : ∀ i j : Fin 4,
      (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → ⟪squareNormals j, squareNormals i⟫ = 0 := by
    rintro i j (rfl | rfl) (rfl | rfl) <;>
      simp [hsn0, hsn1, hsn2, hsn3, EuclideanSpace.inner_single_right]
  have heval : ∀ (i a b : Fin 4), a < b →
      squareSimplePolytopeType.neighborFinset i = {a, b} →
      ⟪squareNormals a, squareNormals i⟫ = 0 →
      ⟪squareNormals b, squareNormals i⟫ = 0 →
      squareSimplePolytopeType.edgeLengthLM i h = h a + h b := by
    intro i a b hab hnb ha0 hb0
    rw [SimplePolytopeType.edgeLengthLM_apply]
    let e := squareSimplePolytopeType.neighborEquiv i
    have hsum := Fintype.sum_equiv e
      (fun k ↦ squareSimplePolytopeType.facetHeightMap (le_refl 2) i h k)
      (fun j ↦ squareSimplePolytopeType.facetHeightMap (le_refl 2) i h (e.symm j))
      fun _ ↦ by simp [e]
    have hterm : ∀ j : squareSimplePolytopeType.neighborFinset i,
        squareSimplePolytopeType.facetHeightMap (le_refl 2) i h (e.symm j) = h j.val := fun j ↦ by
      let m : Fin 4 := j.val
      have hm : m ∈ squareSimplePolytopeType.neighborFinset i := j.property
      rw [hnb] at hm
      have hjab : j.val = a ∨ j.val = b := by simpa [m] using hm
      rw [SimplePolytopeType.facetHeightMap_apply]
      have hidx := squareSimplePolytopeType.neighborIdx_symm_apply i j
      have hin0 : ⟪squareSimplePolytopeType.normals j.val,
          squareSimplePolytopeType.normals i⟫ = 0 := by
        rcases hjab with hj | hj <;> rw [hj]
        · exact ha0
        · exact hb0
      have hscale : squareSimplePolytopeType.facetNormalScale i (e.symm j) = 1 := by
        have hdef : squareSimplePolytopeType.facetNormalScale i (e.symm j) =
            ‖squareSimplePolytopeType.normals (squareSimplePolytopeType.neighborIdx i (e.symm j)) -
              ⟪squareSimplePolytopeType.normals (squareSimplePolytopeType.neighborIdx i (e.symm j)),
                squareSimplePolytopeType.normals i⟫ • squareSimplePolytopeType.normals i‖ := rfl
        rw [hdef, hidx, hin0, zero_smul, sub_zero]
        exact squareSimplePolytopeType.norm_normals j.val
      rw [hscale, inv_one, one_mul, hidx, hin0, mul_zero, sub_zero]
    rw [hsum, Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_coe_sort, hnb,
      Finset.sum_pair hab.ne]
  exact ⟨heval 0 2 3 (by decide) (by decide) (horth 0 2 (.inl rfl) (.inl rfl))
      (horth 0 3 (.inl rfl) (.inr rfl)),
    heval 1 2 3 (by decide) (by decide) (horth 1 2 (.inr rfl) (.inl rfl))
      (horth 1 3 (.inr rfl) (.inr rfl)),
    heval 2 0 1 (by decide) (by decide)
      (by rw [real_inner_comm]; exact horth 0 2 (.inl rfl) (.inl rfl))
      (by rw [real_inner_comm]; exact horth 1 2 (.inr rfl) (.inl rfl)),
    heval 3 0 1 (by decide) (by decide)
      (by rw [real_inner_comm]; exact horth 0 3 (.inl rfl) (.inr rfl))
      (by rw [real_inner_comm]; exact horth 1 3 (.inr rfl) (.inr rfl))⟩

/-- Concrete evaluation witness: on `squareSimplePolytopeType` (`[-1, 1]^2 ⊂ ℝ^2`), the polytope
mixed volume form evaluated on the all-ones height vector `(1, 1, 1, 1)` equals `4`. -/
theorem squareSimplePolytopeType_mixedVolForm_ones :
    squareSimplePolytopeType.mixedVolForm (fun _ : Fin 2 ↦ fun _ : Fin 4 ↦ (1 : ℝ)) = 4 := by
  obtain ⟨h0, h1, h2, h3⟩ := squareSimplePolytopeType_edgeLengthLM_apply (fun _ ↦ 1)
  rw [squareSimplePolytopeType.mixedVolForm_two, Fin.sum_univ_four, h0, h1, h2, h3]; norm_num

/-- Concrete `[Nontrivial]` hyperbolicity witness on `squareSimplePolytopeType`. -/
theorem isHyperbolicForm_squareSimplePolytopeType :
    (squareSimplePolytopeType.mixedBilinForm (le_refl 2) (fun k ↦ Fin.elim0 k)).IsHyperbolicForm :=
  squareSimplePolytopeType.isHyperbolicForm_mixedBilinForm (le_refl 2)
    ⟨_, ones_mem_squareSimplePolytopeType_cone⟩ fun k ↦ Fin.elim0 k

/-- Active positive inertia witness: the mixed bilinear form of `squareSimplePolytopeType` has
`sigPos = 1`. -/
theorem sigPos_squareSimplePolytopeType_eq_one :
    _root_.sigPos
      (squareSimplePolytopeType.mixedBilinForm (le_refl 2) (fun k ↦ Fin.elim0 k)).toQuadraticMap =
      1 :=
  squareSimplePolytopeType.sigPos_mixedBilinForm_eq_one (le_refl 2)
    ⟨_, ones_mem_squareSimplePolytopeType_cone⟩ fun k ↦ Fin.elim0 k

/-- Active negative-square witness: `squareSimplePolytopeType.mixedBilinForm` is not positive
semidefinite (exhibiting `v : Fin 4 → ℝ` orthogonal to `(1, 1, 1, 1)` with `B v v = -4 < 0`). -/
theorem exists_neg_mixedBilinForm_squareSimplePolytopeType :
    ∃ v : Fin 4 → ℝ,
      squareSimplePolytopeType.mixedBilinForm (le_refl 2) (fun k ↦ Fin.elim0 k) v
          (fun _ ↦ 1) = 0 ∧
        squareSimplePolytopeType.mixedBilinForm (le_refl 2) (fun k ↦ Fin.elim0 k) v v = -4 := by
  let v : Fin 4 → ℝ := ![1, 1, -1, -1]
  let z : Fin 0 → Fin 4 → ℝ := fun k ↦ Fin.elim0 k
  refine ⟨v, ?_, ?_⟩
  · obtain ⟨h0, h1, h2, h3⟩ := squareSimplePolytopeType_edgeLengthLM_apply (fun _ ↦ 1)
    rw [SimplePolytopeType.mixedBilinForm_apply, SimplePolytopeType.mixedBilinTuple_succ_succ,
      squareSimplePolytopeType.mixedVolForm_two]
    have hc0 : (Fin.cons v (Fin.cons (fun _ : Fin 4 ↦ (1 : ℝ)) z) : Fin 2 → Fin 4 → ℝ) 0 = v := rfl
    have hc1 : (Fin.cons v (Fin.cons (fun _ : Fin 4 ↦ (1 : ℝ)) z) : Fin 2 → Fin 4 → ℝ) 1 =
        fun _ ↦ 1 := rfl
    rw [hc0, hc1, Fin.sum_univ_four, h0, h1, h2, h3]; simp [v]; norm_num
  · obtain ⟨h0, h1, h2, h3⟩ := squareSimplePolytopeType_edgeLengthLM_apply v
    rw [SimplePolytopeType.mixedBilinForm_apply, SimplePolytopeType.mixedBilinTuple_succ_succ,
      squareSimplePolytopeType.mixedVolForm_two]
    have hc0 : (Fin.cons v (Fin.cons v z) : Fin 2 → Fin 4 → ℝ) 0 = v := rfl
    have hc1 : (Fin.cons v (Fin.cons v z) : Fin 2 → Fin 4 → ℝ) 1 = v := rfl
    rw [hc0, hc1, Fin.sum_univ_four, h0, h1, h2, h3]; simp [v]; norm_num

end SquareWitnesses

end Convex
