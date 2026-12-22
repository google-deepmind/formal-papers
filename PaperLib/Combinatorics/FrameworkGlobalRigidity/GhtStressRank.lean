module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.Congruence
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.GenericRigidity
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.StressMatrix

import PaperLib.Combinatorics.FrameworkGlobalRigidity.GhtStressMap
import PaperLib.Combinatorics.FrameworkGlobalRigidity.Hendrickson
import PaperLib.Combinatorics.FrameworkGlobalRigidity.PsdSliceParity

/-!
# Gortler--Healy--Thurston Stress-Matrix Rank Necessity Proof

This module combines:
* `EuclideanGeometry.isInfinitesimallyRigid_of_isGloballyRigid_of_isGenericConfig` and
  `EuclideanGeometry.exists_stressKernel_measurement_subspace` from `GhtStressMap`,
* Hendrickson's connectivity and minimum-degree obstructions for generic globally rigid frameworks,
* `EuclideanGeometry.not_unique_preimage_psdGram_linearMap` from `PsdSliceParity`,

to prove the Gortler--Healy--Thurston stress-matrix rank necessity theorem: every generic globally
rigid framework $(G, p)$ in $\mathbb{R}^d$ ($d \ge 1$, $|V| \ge d + 2$) admits an equilibrium
stress $\omega$ whose stress matrix has maximal rank $\mathrm{rank}(\Omega(\omega)) = |V| - d - 1$.

## Main declarations

* `EuclideanGeometry.gortlerHealyThurston_exists_stressMatrix_rank_aux`: complete proof in Lean with
  standard axioms of
  the Gortler--Healy--Thurston stress-matrix necessity theorem.
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix

namespace EuclideanGeometry

section GhtStressRankProof

private lemma choose_two_add_eq {d l : ℕ} :
    d * (l + 1) - (d + 1).choose 2 = d * l - d.choose 2 := by
  have hch : (d + 1).choose 2 = d.choose 2 + d := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  rw [hch, Nat.mul_add, mul_one, Nat.add_sub_add_right]

private lemma const_of_adj_eq_of_connected {V α : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (f : V → α) (hadj : ∀ ⦃i j : V⦄, G.Adj i j → f i = f j) (i j : V) :
    f i = f j := by
  obtain ⟨w⟩ := hconn i j
  induction w with
  | nil => rfl
  | @cons u v z huv _ ih => exact (hadj huv).trans ih

/-- Complete proof under standard Lean axioms of the Gortler--Healy--Thurston stress-matrix rank
necessity theorem:
every generic globally rigid framework $(G, p)$ in $\mathbb{R}^d$ ($1 \le d$, $|V| \ge d + 2$)
admits an equilibrium stress $\omega$ with $\mathrm{rank}(\Omega(\omega)) + d + 1 = |V|$. -/
theorem gortlerHealyThurston_exists_stressMatrix_rank_aux {V : Type*} [Fintype V]
    [DecidableEq V] {d : ℕ} {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hV : d + 2 ≤ Fintype.card V) (hp : IsGenericConfig p)
    (hglob : IsGloballyRigid G p) :
    ∃ ω : V → V → ℝ, IsEquilibriumStress G p ω ∧
      (stressMatrix ω).rank + d + 1 = Fintype.card V := by
  classical
  by_contra hno
  push Not at hno
  have hrig : IsInfinitesimallyRigid G p :=
    isInfinitesimallyRigid_of_isGloballyRigid_of_isGenericConfig hV hp hglob
  obtain ⟨ω₀, H, hω₀, hK₀_ge, hH_dim, hH_mem⟩ :=
    exists_stressKernel_measurement_subspace hV hp hglob hno
  -- Step 1: Split K₀ = ker Ω(ω₀) as (ℝ ∙ 1) ⊕ K₁ with finrank K₁ = l > d.
  let K₀ : Submodule ℝ (V → ℝ) := LinearMap.ker (stressMatrix ω₀).mulVecLin
  have h1_mem : Function.const V (1 : ℝ) ∈ K₀ := stressMatrix_mulVec_const ω₀ 1
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h1_ne : (⟨Function.const V (1 : ℝ), h1_mem⟩ : K₀) ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congrArg Subtype.val h) v₀
    norm_num at h0
  let Csub : Submodule ℝ K₀ := Submodule.span ℝ {⟨Function.const V (1 : ℝ), h1_mem⟩}
  obtain ⟨K₁_sub, hcompl⟩ := Submodule.exists_isCompl Csub
  let K₁ : Submodule ℝ (V → ℝ) := K₁_sub.map K₀.subtype
  have hK₁_le : K₁ ≤ K₀ := by rintro x ⟨y, _, rfl⟩; exact y.property
  have hfin_Csub : Module.finrank ℝ Csub = 1 := finrank_span_singleton h1_ne
  have hfin_K₁ : Module.finrank ℝ K₁ = Module.finrank ℝ K₀ - 1 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
    have heq : Module.finrank ℝ K₁ = Module.finrank ℝ K₁_sub :=
      Submodule.finrank_map_subtype_eq K₀ K₁_sub
    omega
  set l : ℕ := Module.finrank ℝ K₁
  have hK₀_ge' : d + 2 ≤ Module.finrank ℝ K₀ := hK₀_ge
  have hl : d < l := by omega
  have hK₀_eq : Module.finrank ℝ K₀ = l + 1 := by omega
  have hH : Module.finrank ℝ H = d * l - d.choose 2 := by
    rw [hH_dim, hK₀_eq, choose_two_add_eq]
  -- Step 2: Choose a basis b of K₁ and establish unique decomposition of K₀ along 1 ⊕ K₁.
  let b : Module.Basis (Fin l) ℝ K₁ := Module.finBasis ℝ K₁
  let bval : Fin l → V → ℝ := fun a i ↦ (b a : V → ℝ) i
  have hdecomp_K₀ : ∀ x ∈ K₀, ∃ (c : ℝ) (w : Fin l → ℝ),
      ∀ i : V, x i = c + ∑ a : Fin l, w a * bval a i := by
    intro x hx
    have hmem_sup : (⟨x, hx⟩ : K₀) ∈ Csub ⊔ K₁_sub := by
      rw [hcompl.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨u, hu, y, hy, huy⟩ := Submodule.mem_sup.mp hmem_sup
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu
    let y₁ : K₁ := ⟨y.val, ⟨y, hy, rfl⟩⟩
    refine ⟨c, fun a ↦ b.repr y₁ a, fun i ↦ ?_⟩
    have hxi : x i = u.val i + y.val i := congr_fun (congrArg Subtype.val huy.symm) i
    have hui : u.val i = c := by
      have := congr_fun (congrArg Subtype.val hc.symm) i
      simpa using this
    have hyi : y.val i = ∑ a : Fin l, b.repr y₁ a * bval a i := by
      have hsum : (y₁ : V → ℝ) i = ((∑ a : Fin l, b.repr y₁ a • b a : K₁) : V → ℝ) i :=
        congr_fun (congrArg Subtype.val (b.sum_repr y₁).symm) i
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
        smul_eq_mul] at hsum
      exact hsum
    rw [hxi, hui, hyi]
  have huniq_bval : ∀ (w : Fin l → ℝ) (c : ℝ),
      (∀ i : V, ∑ a : Fin l, w a * bval a i = c) → w = 0 ∧ c = 0 := by
    intro w c hwc
    let z₁ : K₁ := ∑ a : Fin l, w a • b a
    have hz₁_val : ∀ i : V, (z₁ : V → ℝ) i = c := fun i ↦ by
      simpa [z₁, bval, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
        smul_eq_mul] using hwc i
    have hz₁_mem_K₁sub : (⟨(z₁ : V → ℝ), hK₁_le z₁.property⟩ : K₀) ∈ K₁_sub := by
      rcases z₁.property with ⟨y, hy, hy_eq⟩
      have hsub : (⟨(z₁ : V → ℝ), hK₁_le z₁.property⟩ : K₀) = y := Subtype.ext hy_eq.symm
      rwa [hsub]
    have hz₁_mem_Csub : (⟨(z₁ : V → ℝ), hK₁_le z₁.property⟩ : K₀) ∈ Csub := by
      refine Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext (funext fun i ↦ ?_)⟩
      simpa using (hz₁_val i).symm
    have hz₁_zero_K₀ : (⟨(z₁ : V → ℝ), hK₁_le z₁.property⟩ : K₀) = 0 := by
      have hmem : (⟨(z₁ : V → ℝ), hK₁_le z₁.property⟩ : K₀) ∈ Csub ⊓ K₁_sub :=
        ⟨hz₁_mem_Csub, hz₁_mem_K₁sub⟩
      rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
    have hc0 : c = 0 := by
      have h0 := congr_fun (congrArg Subtype.val hz₁_zero_K₀) v₀
      simpa [hz₁_val v₀] using h0
    have hz₁_zero : z₁ = 0 := Subtype.ext (congrArg (Subtype.val : K₀ → V → ℝ) hz₁_zero_K₀)
    have hw0 : w = 0 := funext fun a ↦ Fintype.linearIndependent_iff.mp b.linearIndependent w
      hz₁_zero a
    exact ⟨hw0, hc0⟩
  -- Step 3: Represent p as qC C₀ + const cp and show C₀.rank = d.
  have hp_mem_K₀ : ∀ s : Fin d, (fun i ↦ p i s) ∈ K₀ := fun s ↦ by
    let ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) s).toLinearMap.comp
        (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv.toLinearMap
    exact hω₀.1.isEquilibriumStress_iff_dual_mulVec_eq_zero.mp hω₀ ℓ
  choose cp C₀_fn hC₀_eq using fun s : Fin d ↦ hdecomp_K₀ (fun i ↦ p i s) (hp_mem_K₀ s)
  let C₀ : Matrix (Fin d) (Fin l) ℝ := fun s a ↦ C₀_fn s a
  let qC : Matrix (Fin d) (Fin l) ℝ → (V → EuclideanSpace ℝ (Fin d)) :=
    fun C i ↦ WithLp.toLp 2 fun s ↦ ∑ a : Fin l, C s a * bval a i
  have hqC_mem_K₀ : ∀ (C : Matrix (Fin d) (Fin l) ℝ) (s : Fin d), (fun i ↦ qC C i s) ∈ K₀ := by
    intro C s
    have hmem_K₁ : (fun i ↦ qC C i s) ∈ K₁ := by
      have heq : (fun i ↦ qC C i s) = (∑ a : Fin l, C s a • (b a : V → ℝ)) := by
        ext i; simp [qC, bval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [heq]
      exact Submodule.sum_mem K₁ fun a _ ↦ Submodule.smul_mem K₁ _ (b a).property
    exact hK₁_le hmem_K₁
  have hp_sub_eq : ∀ i j : V, p i - p j = qC C₀ i - qC C₀ j := fun i j ↦ by
    ext s
    simp only [PiLp.sub_apply, qC, C₀]
    rw [hC₀_eq s i, hC₀_eq s j]
    ring
  have hC₀ : C₀.rank = d := by
    suffices LinearIndependent ℝ C₀.row by simpa using this.rank_matrix
    rw [Fintype.linearIndependent_iff]
    intro α hα
    let ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ ∑ s : Fin d, α s * x s
        map_add' := fun x y ↦ by
          simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ by ring }
    let c : ℝ := -∑ s : Fin d, α s * cp s
    have haff0 : stressAffineEvalMap p (ℓ, c) = 0 := by
      ext i
      simp only [stressAffineEvalMap_apply, Pi.zero_apply, ℓ, c, LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : ∑ s : Fin d, α s * p i s =
          ∑ s : Fin d, α s * cp s + ∑ a : Fin l, (∑ s : Fin d, α s * C₀ s a) * bval a i := by
        calc ∑ s : Fin d, α s * p i s
            = ∑ s : Fin d, (α s * cp s + ∑ a : Fin l, α s * (C₀ s a * bval a i)) := by
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                rw [hC₀_eq s i, mul_add, Finset.mul_sum]
          _ = ∑ s : Fin d, α s * cp s +
                ∑ s : Fin d, ∑ a : Fin l, α s * (C₀ s a * bval a i) := Finset.sum_add_distrib
          _ = ∑ s : Fin d, α s * cp s +
                ∑ a : Fin l, (∑ s : Fin d, α s * C₀ s a) * bval a i := by
                congr 1
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun s _ ↦ by ring
      have hzero_a : ∀ a : Fin l, ∑ s : Fin d, α s * C₀ s a = 0 := fun a ↦ by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply] using congr_fun hα a
      rw [h1]
      simp [hzero_a]
    have hinj :=
      stressAffineEvalMap_injective_of_affineSpan_eq_top (hp.affineSpan_eq_top (by omega))
    have hpair0 : (ℓ, c) = (0, 0) := hinj (haff0.trans (map_zero _).symm)
    have hℓ0 : ℓ = 0 := congrArg Prod.fst hpair0
    intro s
    have hs := DFunLike.congr_fun hℓ0 (EuclideanSpace.single s (1 : ℝ))
    simpa [ℓ, EuclideanSpace.single] using hs
  -- Step 4: Construct linear map L : (Fin l → Fin l → ℝ) →ₗ[ℝ] H matching edge measurements.
  let L_raw : (Fin l → Fin l → ℝ) →ₗ[ℝ] EuclideanSpace ℝ G.edgeSet :=
    { toFun := fun X ↦ WithLp.toLp 2 fun e : G.edgeSet ↦
        Sym2.lift ⟨fun i j ↦ (1 / 2 : ℝ) * ∑ a : Fin l, ∑ a' : Fin l,
            X a a' * (bval a i - bval a j) * (bval a' i - bval a' j),
          fun i j ↦ by
            dsimp only
            congr 1
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ by ring⟩ e.val
      map_add' := fun X Y ↦ by
        ext ⟨e, he⟩
        induction e using Sym2.inductionOn with | _ i j =>
        simp only [PiLp.add_apply, Sym2.lift_mk, Pi.add_apply]
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a' _ ↦ by ring
      map_smul' := fun r X ↦ by
        ext ⟨e, he⟩
        induction e using Sym2.inductionOn with | _ i j =>
        simp only [PiLp.smul_apply, Sym2.lift_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [mul_left_comm r (1 / 2 : ℝ)]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a' _ ↦ by ring }
  have hL_raw_gram : ∀ C : Matrix (Fin d) (Fin l) ℝ,
      L_raw (fun a a' ↦ (Cᵀ * C) a a') =
        WithLp.toLp 2 (fun e : G.edgeSet ↦
          Sym2.lift ⟨fun i j ↦ (1 / 2 : ℝ) * ‖qC C i - qC C j‖ ^ 2,
            fun i j ↦ by dsimp only; rw [norm_sub_rev]⟩ e.val) := by
    intro C
    ext ⟨e, he⟩
    induction e using Sym2.inductionOn with | _ i j =>
    simp only [L_raw, LinearMap.coe_mk, AddHom.coe_mk, Sym2.lift_mk]
    congr 1
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    have hinner : ∑ s : Fin d, ⟪(qC C i - qC C j) s, (qC C i - qC C j) s⟫_ℝ =
        ∑ s : Fin d, ∑ a : Fin l, ∑ a' : Fin l,
          C s a * C s a' * (bval a i - bval a j) * (bval a' i - bval a' j) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, qC]
      have hdiff : ∑ a : Fin l, C s a * bval a i - ∑ a : Fin l, C s a * bval a j =
          ∑ a : Fin l, C s a * (bval a i - bval a j) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hdiff, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a' _ ↦ by ring
    rw [hinner]
    calc ∑ a : Fin l, ∑ a' : Fin l,
            (Cᵀ * C) a a' * (bval a i - bval a j) * (bval a' i - bval a' j)
        = ∑ a : Fin l, ∑ a' : Fin l, ∑ s : Fin d,
            C s a * C s a' * (bval a i - bval a j) * (bval a' i - bval a' j) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      _ = ∑ a : Fin l, ∑ s : Fin d, ∑ a' : Fin l,
            C s a * C s a' * (bval a i - bval a j) * (bval a' i - bval a' j) :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ s : Fin d, ∑ a : Fin l, ∑ a' : Fin l,
            C s a * C s a' * (bval a i - bval a j) * (bval a' i - bval a' j) :=
          Finset.sum_comm
  have hL_raw_gram_mem : ∀ C : Matrix (Fin d) (Fin l) ℝ,
      L_raw (fun a a' ↦ (Cᵀ * C) a a') ∈ H := fun C ↦ by
    rw [hL_raw_gram C]
    exact hH_mem (qC C) (hqC_mem_K₀ C)
  have hL_raw_mem : ∀ X : Fin l → Fin l → ℝ, L_raw X ∈ H := by
    intro X
    let s0 : Fin d := ⟨0, hd⟩
    let eMat : Fin l → Matrix (Fin d) (Fin l) ℝ := fun a s c ↦
      if s = s0 ∧ c = a then 1 else 0
    let eAdd : Fin l → Fin l → Matrix (Fin d) (Fin l) ℝ := fun a b' s c ↦
      if s = s0 then (if c = a then 1 else 0) + (if c = b' then 1 else 0) else 0
    have hsym_eq : L_raw X = L_raw (fun r c ↦ (1 / 2 : ℝ) * (X r c + X c r)) := by
      ext ⟨e, he⟩
      induction e using Sym2.inductionOn with | _ i j =>
      simp only [L_raw, LinearMap.coe_mk, AddHom.coe_mk, Sym2.lift_mk]
      have hswap : ∑ a : Fin l, ∑ a' : Fin l,
            X a' a * (bval a i - bval a j) * (bval a' i - bval a' j) =
          ∑ a : Fin l, ∑ a' : Fin l,
            X a a' * (bval a i - bval a j) * (bval a' i - bval a' j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ by ring
      have hcomb : ∑ a : Fin l, ∑ a' : Fin l,
            (1 / 2 : ℝ) * (X a a' + X a' a) * (bval a i - bval a j) * (bval a' i - bval a' j) =
          (1 / 2 : ℝ) * (∑ a : Fin l, ∑ a' : Fin l,
              X a a' * (bval a i - bval a j) * (bval a' i - bval a' j) +
            ∑ a : Fin l, ∑ a' : Fin l,
              X a' a * (bval a i - bval a j) * (bval a' i - bval a' j)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a' _ ↦ by ring
      rw [hcomb, hswap]
      ring
    have hpol : (fun r c ↦ (1 / 2 : ℝ) * (X r c + X c r)) =
        ∑ a : Fin l, ∑ b' : Fin l, ((1 / 2 : ℝ) * X a b') •
          ((fun r c ↦ ((eAdd a b')ᵀ * eAdd a b') r c) -
           (fun r c ↦ ((eMat a)ᵀ * eMat a) r c) -
           (fun r c ↦ ((eMat b')ᵀ * eMat b') r c)) := by
      ext r c
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hterm : ∀ a b' : Fin l,
          ((eAdd a b')ᵀ * eAdd a b') r c - ((eMat a)ᵀ * eMat a) r c -
            ((eMat b')ᵀ * eMat b') r c =
          (if r = a ∧ c = b' then (1 : ℝ) else 0) + (if r = b' ∧ c = a then 1 else 0) := by
        intro a b'
        have h1 : ((eAdd a b')ᵀ * eAdd a b') r c =
            ((if r = a then (1 : ℝ) else 0) + (if r = b' then 1 else 0)) *
              ((if c = a then 1 else 0) + (if c = b' then 1 else 0)) := by
          rw [Matrix.mul_apply]
          simp only [Matrix.transpose_apply]
          dsimp only [eAdd]
          rw [Finset.sum_eq_single s0]
          · simp
          · intro s _ hs; simp [hs]
          · intro hs; exact (hs (Finset.mem_univ s0)).elim
        have h2 : ((eMat a)ᵀ * eMat a) r c =
            (if r = a then (1 : ℝ) else 0) * (if c = a then 1 else 0) := by
          rw [Matrix.mul_apply]
          simp only [Matrix.transpose_apply]
          dsimp only [eMat]
          rw [Finset.sum_eq_single s0]
          · by_cases hra : r = a <;> by_cases hca : c = a <;> simp [hra, hca]
          · intro s _ hs; simp [hs]
          · intro hs; exact (hs (Finset.mem_univ s0)).elim
        have h3 : ((eMat b')ᵀ * eMat b') r c =
            (if r = b' then (1 : ℝ) else 0) * (if c = b' then 1 else 0) := by
          rw [Matrix.mul_apply]
          simp only [Matrix.transpose_apply]
          dsimp only [eMat]
          rw [Finset.sum_eq_single s0]
          · by_cases hrb : r = b' <;> by_cases hcb : c = b' <;> simp [hrb, hcb]
          · intro s _ hs; simp [hs]
          · intro hs; exact (hs (Finset.mem_univ s0)).elim
        rw [h1, h2, h3]
        have hxw : (if r = a then (1 : ℝ) else 0) * (if c = b' then 1 else 0) =
            if r = a ∧ c = b' then 1 else 0 := by
          by_cases h1 : r = a <;> by_cases h2 : c = b' <;> simp [h1, h2]
        have hyz : (if r = b' then (1 : ℝ) else 0) * (if c = a then 1 else 0) =
            if r = b' ∧ c = a then 1 else 0 := by
          by_cases h1 : r = b' <;> by_cases h2 : c = a <;> simp [h1, h2]
        rw [← hxw, ← hyz]
        ring
      simp_rw [hterm, mul_add, Finset.sum_add_distrib]
      have hs1 : ∑ a : Fin l, ∑ b' : Fin l,
            (1 / 2 : ℝ) * X a b' * (if r = a ∧ c = b' then (1 : ℝ) else 0) =
          (1 / 2 : ℝ) * X r c := by
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single c]
          · simp
          · intro b' _ hb'; simp [hb'.symm]
          · intro hc; exact (hc (Finset.mem_univ c)).elim
        · intro a _ ha
          exact Finset.sum_eq_zero fun b' _ ↦ by simp [ha.symm]
        · intro hr; exact (hr (Finset.mem_univ r)).elim
      have hs2 : ∑ a : Fin l, ∑ b' : Fin l,
            (1 / 2 : ℝ) * X a b' * (if r = b' ∧ c = a then (1 : ℝ) else 0) =
          (1 / 2 : ℝ) * X c r := by
        rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single r]
          · simp
          · intro b' _ hb'; simp [hb'.symm]
          · intro hr; exact (hr (Finset.mem_univ r)).elim
        · intro a _ ha
          exact Finset.sum_eq_zero fun b' _ ↦ by simp [ha.symm]
        · intro hc; exact (hc (Finset.mem_univ c)).elim
      rw [hs1, hs2]
    rw [hsym_eq, hpol, map_sum]
    refine Submodule.sum_mem H fun a _ ↦ ?_
    rw [map_sum]
    refine Submodule.sum_mem H fun b' _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem H _ ?_
    rw [map_sub, map_sub]
    exact H.sub_mem (H.sub_mem (hL_raw_gram_mem (eAdd a b')) (hL_raw_gram_mem (eMat a)))
      (hL_raw_gram_mem (eMat b'))
  let L : (Fin l → Fin l → ℝ) →ₗ[ℝ] H := L_raw.codRestrict H hL_raw_mem
  have hL_gram_apply : ∀ (C : Matrix (Fin d) (Fin l) ℝ) (i j : V) (hij : G.Adj i j),
      ((L (fun a a' ↦ (Cᵀ * C) a a') : H) : EuclideanSpace ℝ G.edgeSet)
        ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ = (1 / 2 : ℝ) * ‖qC C i - qC C j‖ ^ 2 := by
    intro C i j hij
    change L_raw (fun a a' ↦ (Cᵀ * C) a a') ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ = _
    rw [hL_raw_gram C]
    simp
  -- Step 5: Verify the four hypotheses of not_unique_preimage_psdGram_linearMap.
  -- (a) hker: L(CᵀC) = 0 → CᵀC = 0.
  have hker : ∀ C : Matrix (Fin d) (Fin l) ℝ,
      L (fun a a' ↦ (Cᵀ * C) a a') = 0 → Cᵀ * C = 0 := by
    intro C hC0
    have hadj_eq : ∀ ⦃i j : V⦄, G.Adj i j → qC C i = qC C j := fun i j hij ↦ by
      have h0 := hL_gram_apply C i j hij
      rw [hC0] at h0
      simp only [Submodule.coe_zero, PiLp.zero_apply] at h0
      have hnorm : ‖qC C i - qC C j‖ = 0 := by
        have hsq : ‖qC C i - qC C j‖ ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp hsq
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    have hconn : G.Connected := hglob.connected hd hV hp.inGeneralPosition
    have hconst : ∀ i : V, qC C i = qC C v₀ := fun i ↦
      const_of_adj_eq_of_connected hconn (qC C) hadj_eq i v₀
    have hC_zero : C = 0 := by
      ext s a
      have hw : ∀ i : V, ∑ a' : Fin l, C s a' * bval a' i = qC C v₀ s := fun i ↦ by
        exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v s) (hconst i)
      exact congr_fun (huniq_bval (fun a' ↦ C s a') (qC C v₀ s) hw).1 a
    rw [hC_zero, Matrix.transpose_zero, Matrix.zero_mul]
  -- (b) huniq: L(CᵀC) = L(C₀ᵀC₀) → CᵀC = C₀ᵀC₀.
  have huniq : ∀ C : Matrix (Fin d) (Fin l) ℝ,
      L (fun a a' ↦ (Cᵀ * C) a a') = L (fun a a' ↦ (C₀ᵀ * C₀) a a') → Cᵀ * C = C₀ᵀ * C₀ := by
    intro C hEq
    have hequiv : AreFrameworkEquivalent G p (qC C) := by
      rw [areFrameworkEquivalent_iff_norm_sub_sq_eq]
      intro i j hij
      have h1 := hL_gram_apply C i j hij
      have h2 := hL_gram_apply C₀ i j hij
      rw [hEq] at h1
      rw [hp_sub_eq i j]
      linarith
    have hcong : AreFrameworkCongruent (qC C₀) (qC C) := by
      intro i j
      rw [← hp_sub_eq i j]
      exact hglob (qC C) hequiv i j
    obtain ⟨Φ, hΦ⟩ := areFrameworkCongruent_iff_exists_affineIsometryEquiv.mp hcong
    let Qlin := Φ.linearIsometryEquiv
    let t : EuclideanSpace ℝ (Fin d) := Φ 0
    have hΦ_aff : ∀ x, Φ x = Qlin x + t := fun x ↦ by
      have h := Φ.map_vadd (0 : EuclideanSpace ℝ (Fin d)) x
      rw [vadd_eq_add, vadd_eq_add, add_zero] at h
      exact h
    let Q : Matrix (Fin d) (Fin d) ℝ := fun r s ↦ Qlin (EuclideanSpace.single s (1 : ℝ)) r
    have hQ_orth : Qᵀ * Q = 1 := by
      ext s₁ s₂
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply, Matrix.one_apply]
      dsimp only [Q]
      have hin := Qlin.inner_map_map (EuclideanSpace.single s₁ (1 : ℝ))
        (EuclideanSpace.single s₂ (1 : ℝ))
      rw [PiLp.inner_apply] at hin
      have hstd : ⟪EuclideanSpace.single s₁ (1 : ℝ), EuclideanSpace.single s₂ (1 : ℝ)⟫_ℝ =
          if s₁ = s₂ then 1 else 0 := by
        rw [EuclideanSpace.inner_single_left]
        by_cases h : s₁ = s₂ <;> simp [h, EuclideanSpace.single]
      rw [hstd] at hin
      simpa [RCLike.inner_apply, conj_trivial, mul_comm] using hin
    have hQlin_apply : ∀ x (r : Fin d), Qlin x r = ∑ s : Fin d, Q r s * x s := fun x r ↦ by
      have hx : x = ∑ s : Fin d, x s • EuclideanSpace.single s (1 : ℝ) := by
        ext k; simp [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          EuclideanSpace.single, Pi.single_apply]
      conv_lhs => rw [hx]
      simp [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, Q, mul_comm]
    have hC_eq : C = Q * C₀ := by
      ext r a
      have hw : ∀ i : V, ∑ a' : Fin l, (C r a' - (Q * C₀) r a') * bval a' i = t r := fun i ↦ by
        have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v r) (hΦ i)
        rw [hΦ_aff, PiLp.add_apply, hQlin_apply] at hi
        have hLHS : ∑ s : Fin d, Q r s * qC C₀ i s =
            ∑ a' : Fin l, (Q * C₀) r a' * bval a' i := by
          simp only [qC, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
        rw [hLHS] at hi
        change _ = ∑ a' : Fin l, C r a' * bval a' i at hi
        have hsub : ∑ a' : Fin l, (C r a' - (Q * C₀) r a') * bval a' i =
            ∑ a' : Fin l, C r a' * bval a' i - ∑ a' : Fin l, (Q * C₀) r a' * bval a' i := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun a' _ ↦ by ring
        linarith
      have h0 := congr_fun (huniq_bval (fun a' ↦ C r a' - (Q * C₀) r a') (t r) hw).1 a
      exact sub_eq_zero.mp h0
    rw [hC_eq, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q C₀, hQ_orth,
      Matrix.one_mul]
  -- (c) hreg: L(UᵀC₀ + C₀ᵀU) = 0 → UᵀC₀ + C₀ᵀU = 0.
  have hreg : ∀ U : Matrix (Fin d) (Fin l) ℝ,
      L (fun a a' ↦ (Uᵀ * C₀ + C₀ᵀ * U) a a') = 0 → Uᵀ * C₀ + C₀ᵀ * U = 0 := by
    intro U hU0
    have hL_sym : ∀ (i j : V) (hij : G.Adj i j),
        ((L (fun a a' ↦ (Uᵀ * C₀ + C₀ᵀ * U) a a') : H) : EuclideanSpace ℝ G.edgeSet)
          ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ = ⟪p i - p j, qC U i - qC U j⟫_ℝ := by
      intro i j hij
      change L_raw (fun a a' ↦ (Uᵀ * C₀ + C₀ᵀ * U) a a') ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ = _
      simp only [L_raw, LinearMap.coe_mk, AddHom.coe_mk, Sym2.lift_mk, Matrix.add_apply]
      rw [hp_sub_eq i j, PiLp.inner_apply]
      have h1 : ∑ a : Fin l, ∑ a' : Fin l,
            (Uᵀ * C₀) a a' * (bval a i - bval a j) * (bval a' i - bval a' j) =
          ∑ s : Fin d, ⟪(qC C₀ i - qC C₀ j) s, (qC U i - qC U j) s⟫_ℝ := by
        calc ∑ a : Fin l, ∑ a' : Fin l,
                (Uᵀ * C₀) a a' * (bval a i - bval a j) * (bval a' i - bval a' j)
            = ∑ a : Fin l, ∑ a' : Fin l, ∑ s : Fin d,
                U s a * C₀ s a' * (bval a i - bval a j) * (bval a' i - bval a' j) := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          _ = ∑ a : Fin l, ∑ s : Fin d, ∑ a' : Fin l,
                U s a * C₀ s a' * (bval a i - bval a j) * (bval a' i - bval a' j) :=
              Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
          _ = ∑ s : Fin d, ∑ a : Fin l, ∑ a' : Fin l,
                U s a * C₀ s a' * (bval a i - bval a j) * (bval a' i - bval a' j) :=
              Finset.sum_comm
          _ = ∑ s : Fin d, ⟪(qC C₀ i - qC C₀ j) s, (qC U i - qC U j) s⟫_ℝ := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, qC]
              have hdU : ∑ a : Fin l, U s a * bval a i - ∑ a : Fin l, U s a * bval a j =
                  ∑ a : Fin l, U s a * (bval a i - bval a j) := by
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun a _ ↦ by ring
              have hdC : ∑ a' : Fin l, C₀ s a' * bval a' i - ∑ a' : Fin l, C₀ s a' * bval a' j =
                  ∑ a' : Fin l, C₀ s a' * (bval a' i - bval a' j) := by
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun a' _ ↦ by ring
              rw [hdU, hdC, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun a' _ ↦ by ring
      have h2 : ∑ a : Fin l, ∑ a' : Fin l,
            (C₀ᵀ * U) a a' * (bval a i - bval a j) * (bval a' i - bval a' j) =
          ∑ a : Fin l, ∑ a' : Fin l,
            (Uᵀ * C₀) a a' * (bval a i - bval a j) * (bval a' i - bval a' j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
        have htr : (C₀ᵀ * U) a' a = (Uᵀ * C₀) a a' := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
        rw [htr]; ring
      have hsplit : ∑ a : Fin l, ∑ a' : Fin l,
            ((Uᵀ * C₀) a a' + (C₀ᵀ * U) a a') *
              (bval a i - bval a j) * (bval a' i - bval a' j) =
          ∑ a : Fin l, ∑ a' : Fin l,
            (Uᵀ * C₀) a a' * (bval a i - bval a j) * (bval a' i - bval a' j) +
          ∑ a : Fin l, ∑ a' : Fin l,
            (C₀ᵀ * U) a a' * (bval a i - bval a j) * (bval a' i - bval a' j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a' _ ↦ by ring
      rw [hsplit, h2, h1]; ring
    have hker_flex : qC U ∈ LinearMap.ker (asimowRothRigidityMap G p) := by
      rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]
      intro i j hij
      have h := hL_sym i j hij
      rw [hU0] at h
      exact h.symm
    have htriv : qC U ∈ trivialFlexSubmodule p := by
      rwa [isInfinitesimallyRigid_iff.mp hrig] at hker_flex
    obtain ⟨v, hv_rm, hv_eq⟩ := mem_trivialFlexSubmodule_iff.mp htriv
    obtain ⟨A, hA_skew, t₀, hAt⟩ := isInfinitesimalRigidMotion_iff_exists_skewSymmetric_add_const.mp
      hv_rm
    let t : EuclideanSpace ℝ (Fin d) := A (WithLp.toLp 2 cp) + t₀
    have hU_aff : ∀ i : V, qC U i = A (qC C₀ i) + t := fun i ↦ by
      have hp_eq : p i = qC C₀ i + WithLp.toLp 2 cp := by
        ext s; simp only [PiLp.add_apply, qC, C₀]; rw [hC₀_eq s i]; ring
      have hi : v (p i) = qC U i := congr_fun hv_eq i
      rw [← hi, hAt (p i), hp_eq, map_add, add_assoc]
    let Amat : Matrix (Fin d) (Fin d) ℝ := fun r s ↦ A (EuclideanSpace.single s (1 : ℝ)) r
    have hA_anti : Amatᵀ + Amat = 0 := by
      ext r s
      rw [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply]
      dsimp only [Amat]
      have hsk := hA_skew (EuclideanSpace.single r (1 : ℝ)) (EuclideanSpace.single s (1 : ℝ))
      rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left] at hsk
      simpa using hsk
    have hA_apply : ∀ x (r : Fin d), A x r = ∑ s : Fin d, Amat r s * x s := fun x r ↦ by
      have hx : x = ∑ s : Fin d, x s • EuclideanSpace.single s (1 : ℝ) := by
        ext k; simp [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          EuclideanSpace.single, Pi.single_apply]
      conv_lhs => rw [hx]
      simp [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, Amat, mul_comm]
    have hU_eq : U = Amat * C₀ := by
      ext r a
      have hw : ∀ i : V, ∑ a' : Fin l, (U r a' - (Amat * C₀) r a') * bval a' i = t r := fun i ↦ by
        have hi := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x r) (hU_aff i)
        rw [PiLp.add_apply, hA_apply] at hi
        have hRHS : ∑ s : Fin d, Amat r s * qC C₀ i s =
            ∑ a' : Fin l, (Amat * C₀) r a' * bval a' i := by
          simp only [qC, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
        rw [hRHS] at hi
        change ∑ a' : Fin l, U r a' * bval a' i = _ at hi
        have hsub : ∑ a' : Fin l, (U r a' - (Amat * C₀) r a') * bval a' i =
            ∑ a' : Fin l, U r a' * bval a' i - ∑ a' : Fin l, (Amat * C₀) r a' * bval a' i := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun a' _ ↦ by ring
        linarith
      have h0 := congr_fun (huniq_bval (fun a' ↦ U r a' - (Amat * C₀) r a') (t r) hw).1 a
      exact sub_eq_zero.mp h0
    rw [hU_eq, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_add, ← Matrix.add_mul,
      hA_anti, Matrix.zero_mul, Matrix.mul_zero]
  -- (d) hy₁: y₁ = -L(C₀ᵀC₀) is not in the PSD Gram image since G has an edge and p is injective.
  let y₁ : H := -L (fun a a' ↦ (C₀ᵀ * C₀) a a')
  have hy₁ : ∀ C : Matrix (Fin d) (Fin l) ℝ, L (fun a a' ↦ (Cᵀ * C) a a') ≠ y₁ := by
    have hdeg_pos : 0 < G.degree v₀ :=
      lt_of_lt_of_le (by omega) (hglob.degree_ge hd hV hp.inGeneralPosition v₀)
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hdeg_pos
    have hadj : G.Adj v₀ w₀ := (G.mem_neighborFinset v₀ w₀).mp hw₀
    have hpne : p v₀ ≠ p w₀ := fun h ↦ hadj.ne (hp.injective (by omega) h)
    have hpos : 0 < (1 / 2 : ℝ) * ‖p v₀ - p w₀‖ ^ 2 := by
      have hn : 0 < ‖p v₀ - p w₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpne)
      positivity
    intro C hEq
    have h1 := hL_gram_apply C v₀ w₀ hadj
    have h2 := hL_gram_apply C₀ v₀ w₀ hadj
    have hneg : ((y₁ : H) : EuclideanSpace ℝ G.edgeSet) ⟨s(v₀, w₀), G.mem_edgeSet.mpr hadj⟩ =
        -((1 / 2 : ℝ) * ‖qC C₀ v₀ - qC C₀ w₀‖ ^ 2) := by
      simpa [y₁] using congrArg Neg.neg h2
    rw [hEq, hneg, ← hp_sub_eq v₀ w₀] at h1
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖qC C v₀ - qC C w₀‖ ^ 2 := by positivity
    linarith
  exact not_unique_preimage_psdGram_linearMap hd hl hH L hker C₀ hC₀ huniq hreg y₁ hy₁

end GhtStressRankProof

end EuclideanGeometry
