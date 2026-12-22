/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.FlagVarieties.ParabolicBruhat
public import PaperLib.AlgebraicGeometry.FlagVarieties.Zariski
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.Topology.LocallyClosed

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Zariski Topology on Complete Flags, Bruhat Cells, and Projective Spaces

Quotient Zariski topologies on $\mathrm{Fl}_n(K^n)$ and $\mathbb{P}(K^n)$, closedness of Schubert
intersection-dimension loci via minor vanishing, rank characterization and Zariski local closedness
of Bruhat cells and projective Schubert strata, and the pure-topology unique open dense orbit
theorem.

## Main declarations

* `Module.CompleteFlag.completeFlagZariskiTopology`, `completeFlagLeftMulHomeomorph`,
  `continuous_smul_stdCompleteFlag`, `isOpenMap_smul_stdCompleteFlag`,
  `isIrreducible_orbit_completeFlag`, `isClosed_le_finrank_inf`, `bruhatCell_eq_borel_orbit`,
  `mem_bruhatCell_iff_finrank_inf`, `isLocallyClosed_bruhatCell`, `isLocallyClosed_smul_bruhatCell`,
  `isLocallyClosed_bruhatCell_finTwo_rat`.
* `Projectivization.projectivizationZariskiTopology`, `schubertStratum`,
  `exists_isOpen_inter_schubertStratum_union_of_lt`,
  `exists_isOpen_inter_schubertStratum_union_succ`.
* `AlgebraicGeometry.subset_closure_and_inter_nonempty_of_isIrreducible_of_isOpen_inter`,
  `AlgebraicGeometry.existsUnique_isOpen_orbit_of_isIrreducible_finite_isLocallyClosed`.

## References

* Mark Colarusso, Sam Evens, *Orbits on a product of two flags and a line and the Bruhat Order,
  I*, arXiv:2502.10912 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Matrix

namespace Module.CompleteFlag
section CompleteFlagZariski

/-- The canonical Zariski topology on $\mathrm{Fl}_n(K^n)$, coinduced from `glZariskiTopology n K`
along $g \mapsto g \cdot F^{\mathrm{std}}_\bullet$. Intentionally non-instance. -/
@[instance_reducible]
noncomputable def completeFlagZariskiTopology (n : ℕ) (K : Type*) [Field K] :
    TopologicalSpace (CompleteFlag K n (Fin n → K)) :=
  TopologicalSpace.coinduced (fun g : GL (Fin n) K ↦ g • stdCompleteFlag K n)
    (Matrix.GeneralLinearGroup.glZariskiTopology n K)

variable {n : ℕ} {K : Type*} [Field K]

/-- The orbit projection $g \mapsto g \cdot F^{\mathrm{std}}_\bullet$ is Zariski-continuous. -/
theorem continuous_smul_stdCompleteFlag :
    @Continuous (GL (Fin n) K) (CompleteFlag K n (Fin n → K))
      (Matrix.GeneralLinearGroup.glZariskiTopology n K) (completeFlagZariskiTopology n K)
      (fun g ↦ g • stdCompleteFlag K n) := by
  let _ := Matrix.GeneralLinearGroup.glZariskiTopology n K; let _ := completeFlagZariskiTopology n K
  exact continuous_coinduced_rng

/-- Left translation $F \mapsto g \cdot F$ on $\mathrm{Fl}_n(K^n)$ is a Zariski homeomorphism. -/
noncomputable def completeFlagLeftMulHomeomorph (g : GL (Fin n) K) :
    @Homeomorph (CompleteFlag K n (Fin n → K)) (CompleteFlag K n (Fin n → K))
      (completeFlagZariskiTopology n K) (completeFlagZariskiTopology n K) :=
  let _ := Matrix.GeneralLinearGroup.glZariskiTopology n K; let _ := completeFlagZariskiTopology n K
  have hcont (a : GL (Fin n) K) : Continuous (fun F : CompleteFlag K n (Fin n → K) ↦ a • F) := by
    rw [continuous_coinduced_dom, show (fun F : CompleteFlag K n (Fin n → K) ↦ a • F) ∘
        (fun h : GL (Fin n) K ↦ h • stdCompleteFlag K n) = (fun h : GL (Fin n) K ↦
          h • stdCompleteFlag K n) ∘ Matrix.GeneralLinearGroup.glLeftMulHomeomorph a by
        funext h; simp [mul_smul]]
    exact continuous_smul_stdCompleteFlag.comp
      (Matrix.GeneralLinearGroup.glLeftMulHomeomorph a).continuous
  { toEquiv := MulAction.toPerm g, continuous_toFun := hcont g, continuous_invFun := hcont g⁻¹ }

@[simp, grind =] theorem completeFlagLeftMulHomeomorph_apply (g : GL (Fin n) K)
    (F : CompleteFlag K n (Fin n → K)) : completeFlagLeftMulHomeomorph g F = g • F := by rfl

@[simp, grind =] theorem completeFlagLeftMulHomeomorph_symm_apply (g : GL (Fin n) K)
    (F : CompleteFlag K n (Fin n → K)) :
    (@Homeomorph.symm _ _ (completeFlagZariskiTopology n K) (completeFlagZariskiTopology n K)
      (completeFlagLeftMulHomeomorph g)) F = g⁻¹ • F := by rfl

/-- The orbit projection $g \mapsto g \cdot F^{\mathrm{std}}_\bullet$ is an open map. -/
theorem isOpenMap_smul_stdCompleteFlag :
    @IsOpenMap (GL (Fin n) K) (CompleteFlag K n (Fin n → K))
      (Matrix.GeneralLinearGroup.glZariskiTopology n K) (completeFlagZariskiTopology n K)
      (fun g ↦ g • stdCompleteFlag K n) := by
  let _ := Matrix.GeneralLinearGroup.glZariskiTopology n K; let _ := completeFlagZariskiTopology n K
  intro U hU; rw [isOpen_coinduced]
  have hpre : (fun g : GL (Fin n) K ↦ g • stdCompleteFlag K n) ⁻¹'
      ((fun g : GL (Fin n) K ↦ g • stdCompleteFlag K n) '' U) =
      ⋃ b : TauCeti.upperTriangularGroup (Fin n) K,
        Matrix.GeneralLinearGroup.glRightMulHomeomorph (b : GL (Fin n) K) '' U := by
    ext g; simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion,
      Matrix.GeneralLinearGroup.glRightMulHomeomorph_apply]; constructor
    · rintro ⟨u, hu, hgu⟩
      exact ⟨⟨u⁻¹ * g, by rw [← stabilizer_stdCompleteFlag, MulAction.mem_stabilizer_iff, mul_smul,
        ← hgu, inv_smul_smul]⟩, u, hu, by group⟩
    · rintro ⟨b, u, hu, rfl⟩
      have hb : (b : GL (Fin n) K) • stdCompleteFlag K n = stdCompleteFlag K n :=
        MulAction.mem_stabilizer_iff.1 ((stabilizer_stdCompleteFlag K n).symm ▸ b.property)
      exact ⟨u, hu, by rw [mul_smul, hb]⟩
  rw [hpre]; exact isOpen_iUnion fun b ↦
    (Matrix.GeneralLinearGroup.glRightMulHomeomorph (b : GL (Fin n) K)).isOpenMap U hU

/-- Image of any Zariski-irreducible subset $S \subseteq \mathrm{GL}_n(K)$ under
$g \mapsto g \cdot F$ is Zariski-irreducible in `completeFlagZariskiTopology n K`. -/
theorem isIrreducible_orbit_completeFlag {S : Set (GL (Fin n) K)}
    (hS : @IsIrreducible (GL (Fin n) K) (Matrix.GeneralLinearGroup.glZariskiTopology n K) S)
    (F : CompleteFlag K n (Fin n → K)) :
    @IsIrreducible (CompleteFlag K n (Fin n → K)) (completeFlagZariskiTopology n K)
      ((fun g : GL (Fin n) K ↦ g • F) '' S) := by
  let _ := Matrix.GeneralLinearGroup.glZariskiTopology n K; let _ := completeFlagZariskiTopology n K
  obtain ⟨h, rfl⟩ := exists_gl_smul_stdCompleteFlag F
  have hcont : Continuous (fun g : GL (Fin n) K ↦ g • (h • stdCompleteFlag K n)) := by
    rw [show (fun g : GL (Fin n) K ↦ g • (h • stdCompleteFlag K n)) =
        (fun x : GL (Fin n) K ↦ x • stdCompleteFlag K n) ∘
          Matrix.GeneralLinearGroup.glRightMulHomeomorph h by funext g; simp [mul_smul]]
    exact continuous_smul_stdCompleteFlag.comp
      (Matrix.GeneralLinearGroup.glRightMulHomeomorph h).continuous
  exact hS.image _ hcont.continuousOn

private lemma finrank_range_mulVecLin_le_iff_det_submatrix_eq_zero {m p k : ℕ}
    (M : Matrix (Fin m) (Fin p) K) :
    Module.finrank K (LinearMap.range M.mulVecLin) ≤ k ↔
      ∀ (ρ : Fin (k + 1) → Fin m) (γ : Fin (k + 1) → Fin p), (M.submatrix ρ γ).det = 0 := by
  classical
  constructor
  · intro hle ρ γ
    let push : (Fin (k + 1) → K) →ₗ[K] (Fin p → K) :=
      { toFun := fun v ↦ ∑ j : Fin (k + 1), v j • Pi.single (γ j) (1 : K)
        map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by simp [Finset.smul_sum, mul_smul] }
    let res : (Fin m → K) →ₗ[K] (Fin (k + 1) → K) :=
      { toFun := fun w i ↦ w (ρ i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hcomp : (M.submatrix ρ γ).mulVecLin = res ∘ₗ M.mulVecLin ∘ₗ push := by
      ext v i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        LinearMap.comp_apply, res, push, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    by_contra hdet
    obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
    have hinj : Function.Injective (M.submatrix ρ γ).mulVecLin := fun u v huv ↦ by
      have h1 := congrArg (fun w ↦
        ((U⁻¹ : (Matrix (Fin (k + 1)) (Fin (k + 1)) K)ˣ) :
          Matrix (Fin (k + 1)) (Fin (k + 1)) K) *ᵥ w) huv
      simpa only [Matrix.mulVecLin_apply, ← hU, Matrix.mulVec_mulVec, Units.inv_mul,
        Matrix.one_mulVec] using h1
    have hcard : k + 1 = Module.finrank K (LinearMap.range (M.submatrix ρ γ).mulVecLin) := by
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
    have hsub : LinearMap.range (M.submatrix ρ γ).mulVecLin ≤
        (LinearMap.range M.mulVecLin).map res := by
      rintro _ ⟨v, rfl⟩; rw [hcomp]; exact ⟨M.mulVecLin (push v), ⟨push v, rfl⟩, rfl⟩
    have := (Submodule.finrank_mono hsub).trans ((Submodule.finrank_map_le res _).trans hle); omega
  · intro hmin; by_contra hgt
    have hk : k + 1 ≤ Module.finrank K (LinearMap.range M.mulVecLin) := by omega
    have hspan : Submodule.span K (Set.range fun j : Fin p ↦ fun i : Fin m ↦ M i j) =
        LinearMap.range M.mulVecLin := by
      refine le_antisymm (Submodule.span_le.2 ?_) ?_
      · rintro _ ⟨j, rfl⟩; exact ⟨Pi.single j 1, by ext i; simp⟩
      · rintro _ ⟨v, rfl⟩
        have hv : v = ∑ j : Fin p, v j • Pi.single j (1 : K) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hv, map_sum]; refine Submodule.sum_mem _ fun j _ ↦ ?_
        rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, by ext i; simp⟩)
    obtain ⟨s, hs_sub, hs_span, hs_ind⟩ :=
      exists_linearIndependent K (Set.range fun j : Fin p ↦ fun i : Fin m ↦ M i j)
    let v_s : s → LinearMap.range M.mulVecLin :=
      fun x ↦ ⟨x.val, by rw [← hspan]; exact Submodule.subset_span (hs_sub x.property)⟩
    have hv_s_ind : LinearIndependent K v_s :=
      LinearIndependent.of_comp (LinearMap.range M.mulVecLin).subtype hs_ind
    let b : Module.Basis s K (LinearMap.range M.mulVecLin) := Module.Basis.mk hv_s_ind (by
      rw [← Submodule.map_le_map_iff_of_injective (LinearMap.range M.mulVecLin).injective_subtype,
        Submodule.map_top, Submodule.range_subtype, Submodule.map_span]
      have h1 : (LinearMap.range M.mulVecLin).subtype '' Set.range v_s = s := by
        ext y; simp only [Set.mem_image, Set.mem_range, v_s, Submodule.coe_subtype]
        exact ⟨by rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact x.property, fun hy ↦
          ⟨⟨y, by rw [← hspan]; exact Submodule.subset_span (hs_sub hy)⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩⟩
      rw [h1, hs_span, hspan])
    have hcard : k + 1 ≤ Nat.card s := by rwa [Module.finrank_eq_nat_card_basis b] at hk
    have hs_fin : s.Finite := (Set.finite_range fun j : Fin p ↦ fun i : Fin m ↦ M i j).subset hs_sub
    let _ : Fintype s := hs_fin.fintype
    have hcard' : k + 1 ≤ Fintype.card s := by rwa [Nat.card_eq_fintype_card] at hcard
    let e : Fin (k + 1) ↪ s := (Fin.castLEEmb hcard').trans (Fintype.equivFin s).symm.toEmbedding
    choose γ hγ using fun a : Fin (k + 1) ↦ hs_sub (e a).property
    let N : Matrix (Fin m) (Fin (k + 1)) K := fun i a ↦ M i (γ a)
    have hN_lin : LinearIndependent K (fun a : Fin (k + 1) ↦ fun i : Fin m ↦ N i a) := by
      have heq : (fun a : Fin (k + 1) ↦ fun i : Fin m ↦ N i a) = (fun a ↦ (e a : Fin m → K)) :=
        funext hγ
      rw [heq]; exact hs_ind.comp _ e.injective
    have hrow_span : Submodule.span K (Set.range N) = ⊤ := by
      by_contra hne
      obtain ⟨φ, hφ0, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
      let v : Fin (k + 1) → K := fun a ↦ φ (Pi.single a 1)
      have hv0 : v ≠ 0 := fun h0 ↦ hφ0 <| LinearMap.ext fun w ↦ by
        have hw : w = ∑ a : Fin (k + 1), w a • Pi.single a (1 : K) := by
          ext a; simp [Finset.sum_apply, Pi.single_apply]
        rw [hw, map_sum, LinearMap.zero_apply]
        exact Finset.sum_eq_zero fun a _ ↦ by
          rw [map_smul, show φ (Pi.single a 1) = 0 from congrFun h0 a, smul_zero]
      have hsum0 : ∑ a : Fin (k + 1), v a • (fun i : Fin m ↦ N i a) = 0 := by
        ext i; have hNi : N i ∈ LinearMap.ker φ := hφ_ker (Submodule.subset_span ⟨i, rfl⟩)
        have hd : N i = ∑ a : Fin (k + 1), N i a • Pi.single a (1 : K) := by
          ext a; simp [Finset.sum_apply, Pi.single_apply]
        rw [LinearMap.mem_ker, hd, map_sum] at hNi
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, v] using hNi
      exact hv0 (funext fun a ↦ (Fintype.linearIndependent_iff.1 hN_lin v hsum0) a)
    obtain ⟨t, ht_sub, ht_span, ht_ind⟩ := exists_linearIndependent K (Set.range N)
    have ht_card : Nat.card t = k + 1 := by
      rw [← Module.finrank_eq_nat_card_basis
        (Module.Basis.mk ht_ind (by rw [Subtype.range_coe, ht_span, hrow_span])),
        Module.finrank_fin_fun]
    let _ : Fintype t := ((Set.finite_range N).subset ht_sub).fintype
    let f : Fin (k + 1) ≃ t :=
      (Fintype.equivFinOfCardEq (by simp [← Nat.card_eq_fintype_card, ht_card])).symm
    choose ρ hρ using fun a : Fin (k + 1) ↦ ht_sub (f a).property
    have hrows_lin : LinearIndependent K (fun a : Fin (k + 1) ↦ (M.submatrix ρ γ) a) := by
      have heq : (fun a : Fin (k + 1) ↦ (M.submatrix ρ γ) a) =
          (fun a ↦ (f a : Fin (k + 1) → K)) := funext hρ
      rw [heq]; exact ht_ind.comp _ f.injective
    obtain ⟨c, hc0, hc_mul⟩ := Matrix.exists_vecMul_eq_zero_iff.2 (hmin ρ γ)
    have hrel : ∑ a : Fin (k + 1), c a • (M.submatrix ρ γ) a = 0 := by
      ext b; simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using congrFun hc_mul b
    exact hc0 (funext fun a ↦ (Fintype.linearIndependent_iff.1 hrows_lin c hrel) a)

/-- **Closedness of intersection-dimension loci**: $\{F : r \le \dim_K(F_p \cap W)\}$ is
Zariski-closed in `completeFlagZariskiTopology n K`. -/
theorem isClosed_le_finrank_inf (p : Fin (n + 1)) (W : Submodule K (Fin n → K)) (r : ℕ) :
    @IsClosed (CompleteFlag K n (Fin n → K)) (completeFlagZariskiTopology n K)
      {F : CompleteFlag K n (Fin n → K) | r ≤ Module.finrank K ↥(F.subspace p ⊓ W)} := by
  classical
  let _ := Matrix.GeneralLinearGroup.glZariskiTopology n K
  let _ := completeFlagZariskiTopology n K
  let _ := AlgebraicGeometry.affineZariskiTopology K (Fin n × Fin n)
  rw [isClosed_coinduced]
  by_cases hrp : p.val < r
  · have hempty : (fun g : GL (Fin n) K ↦ g • stdCompleteFlag K n) ⁻¹'
        {F : CompleteFlag K n (Fin n → K) | r ≤ Module.finrank K ↥(F.subspace p ⊓ W)} = ∅ := by
      ext g; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_le]
      exact (Submodule.finrank_mono inf_le_left).trans_lt
        (by rw [(g • stdCompleteFlag K n).finrank_subspace]; exact hrp)
    rw [hempty]; exact isClosed_empty
  · push Not at hrp
    let m := Module.finrank K ((Fin n → K) ⧸ W)
    let b : Module.Basis (Fin m) K ((Fin n → K) ⧸ W) := Module.finBasis K ((Fin n → K) ⧸ W)
    let L : (Fin n → K) →ₗ[K] (Fin m → K) := b.equivFun.toLinearMap ∘ₗ W.mkQ
    have hkerL : LinearMap.ker L = W := by ext v; simp [L]
    let ιp : (Fin p.val → K) →ₗ[K] (Fin n → K) :=
      { toFun := fun v j ↦ if h : j.val < p.val then v ⟨j.val, h⟩ else 0
        map_add' := fun _ _ ↦ by ext j; dsimp; split_ifs <;> simp
        map_smul' := fun _ _ ↦ by ext j; dsimp; split_ifs <;> simp }
    have hιp_inj : Function.Injective ιp := fun u v huv ↦ by
      ext j; have := congrFun huv ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ p.isLt)⟩
      simpa [ιp, j.isLt] using this
    have hιp_range : LinearMap.range ιp = (stdCompleteFlag K n).subspace p := by
      ext v; rw [LinearMap.mem_range, mem_stdCompleteFlag_subspace_iff]; constructor
      · rintro ⟨u, rfl⟩ j hj
        have hnot : ¬ j.val < p.val := by have : p.val ≤ j.val := hj; omega
        simp [ιp, hnot]
      · intro hv; refine ⟨fun j ↦ v ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ p.isLt)⟩, ?_⟩
        ext j; by_cases hj : j.val < p.val
        · simp [ιp, hj]
        · simp [ιp, hj, hv j (Fin.le_def.2 (by simpa [Fin.val_castSucc] using not_lt.1 hj))]
    let A : Matrix (Fin m) (Fin n) K := LinearMap.toMatrix' L; let k := p.val - r
    let Mpoly : Matrix (Fin m) (Fin p.val) (MvPolynomial (Fin n × Fin n) K) :=
      Matrix.of fun i j ↦ ∑ l : Fin n, MvPolynomial.C (A i l) *
        MvPolynomial.X (l, ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ p.isLt)⟩)
    let minorPoly (ρ : Fin (k + 1) → Fin m) (γ : Fin (k + 1) → Fin p.val) :
        MvPolynomial (Fin n × Fin n) K := (Mpoly.submatrix ρ γ).det
    let I : Ideal (MvPolynomial (Fin n × Fin n) K) :=
      Ideal.span (Set.range fun pair : (Fin (k + 1) → Fin m) × (Fin (k + 1) → Fin p.val) ↦
        minorPoly pair.1 pair.2)
    have hpre : (fun g : GL (Fin n) K ↦ g • stdCompleteFlag K n) ⁻¹'
        {F : CompleteFlag K n (Fin n → K) | r ≤ Module.finrank K ↥(F.subspace p ⊓ W)} =
        (fun (g : GL (Fin n) K) (p : Fin n × Fin n) ↦ (g : Matrix (Fin n) (Fin n) K) p.1 p.2) ⁻¹'
          MvPolynomial.zeroLocus K I := by
      ext g
      let Tg : (Fin p.val → K) →ₗ[K] (Fin m → K) :=
        L ∘ₗ (g : Matrix (Fin n) (Fin n) K).mulVecLin ∘ₗ ιp
      let Mg : Matrix (Fin m) (Fin p.val) K := Matrix.of fun i j ↦
        ∑ l : Fin n, A i l *
          (g : Matrix (Fin n) (Fin n) K) l
            ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ p.isLt)⟩
      have hTg_eq : Tg = Mg.mulVecLin := by
        apply LinearMap.ext; intro v; funext i
        have hLA : L = A.mulVecLin := by
          change L = Matrix.toLin' (LinearMap.toMatrix' L)
          exact (LinearMap.toMatrix'.symm_apply_apply L).symm
        change (L ((g : Matrix (Fin n) (Fin n) K) *ᵥ ιp v)) i = (Mg *ᵥ v) i
        rw [hLA]; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Mg,
          Matrix.of_apply, Finset.sum_mul]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hsum_split : ∑ j : Fin n, (g : Matrix (Fin n) (Fin n) K) l j * ιp v j =
            ∑ j : Fin p.val, (g : Matrix (Fin n) (Fin n) K) l
                ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ p.isLt)⟩ * v j := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val < p.val)]
          have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < p.val),
              (g : Matrix (Fin n) (Fin n) K) l j * ιp v j = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hnot : ¬ j.val < p.val := (Finset.mem_filter.1 hj).2; simp [ιp, hnot]
          rw [hzero, add_zero]
          exact Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.1 hj).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin p.val → ℕ) h))
            (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ p.isLt)⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
            fun j hj ↦ by simp [ιp, (Finset.mem_filter.1 hj).2]
        rw [hsum_split, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hker_eq : Module.finrank K (LinearMap.ker Tg) =
          Module.finrank K ↥((g • stdCompleteFlag K n).subspace p ⊓ W) := by
        let φ : (Fin p.val → K) →ₗ[K] (Fin n → K) :=
          (g : Matrix (Fin n) (Fin n) K).mulVecLin ∘ₗ ιp
        have hφ_inj : Function.Injective φ :=
          (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv.injective.comp hιp_inj
        have hmap : (LinearMap.ker Tg).map φ = (g • stdCompleteFlag K n).subspace p ⊓ W := by
          ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_inf,
            smul_subspace, ← hιp_range, LinearMap.range_eq_map]
          constructor
          · rintro ⟨v, hv, rfl⟩
            exact ⟨⟨ιp v, ⟨v, Submodule.mem_top, rfl⟩, rfl⟩, by rw [← hkerL]; exact hv⟩
          · rintro ⟨⟨_, ⟨v, -, rfl⟩, rfl⟩, hxW⟩
            exact ⟨v, by rwa [← hkerL] at hxW, rfl⟩
        rw [← hmap]; exact ((LinearMap.ker Tg).equivMapOfInjective φ hφ_inj).finrank_eq
      have hnull := LinearMap.finrank_range_add_finrank_ker Tg
      rw [Module.finrank_fin_fun, hker_eq, hTg_eq] at hnull
      have hr_iff : r ≤ Module.finrank K ↥((g • stdCompleteFlag K n).subspace p ⊓ W) ↔
          Module.finrank K (LinearMap.range Mg.mulVecLin) ≤ k := by dsimp only [k]; omega
      have haeval_minor (ρ : Fin (k + 1) → Fin m) (γ : Fin (k + 1) → Fin p.val) :
          MvPolynomial.aeval (fun q ↦ (g : Matrix (Fin n) (Fin n) K) q.1 q.2) (minorPoly ρ γ) =
            (Mg.submatrix ρ γ).det := by
        dsimp only [minorPoly]; change (MvPolynomial.aeval _).toRingHom _ = _
        rw [RingHom.map_det]; congr 1; ext a b; simp [Mpoly, Mg, map_sum, map_mul]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, I, MvPolynomial.zeroLocus_span]
      rw [hr_iff, finrank_range_mulVecLin_le_iff_det_submatrix_eq_zero]
      exact ⟨fun h q ⟨⟨ρ, γ⟩, hq⟩ ↦ hq ▸ (haeval_minor ρ γ).trans (h ρ γ),
        fun h ρ γ ↦ (haeval_minor ρ γ).symm.trans (h (minorPoly ρ γ) ⟨(ρ, γ), rfl⟩)⟩
    rw [hpre]
    have hcont : @Continuous (GL (Fin n) K) (Fin n × Fin n → K)
        (Matrix.GeneralLinearGroup.glZariskiTopology n K)
        (AlgebraicGeometry.affineZariskiTopology K (Fin n × Fin n))
        (fun g p ↦ (g : Matrix (Fin n) (Fin n) K) p.1 p.2) := by
      rw [Matrix.GeneralLinearGroup.glZariskiTopology_def]; exact continuous_induced_dom
    exact (AlgebraicGeometry.isClosed_affineZariski_zeroLocus I).preimage hcont

/-- Every Bruhat cell $C_w$ is the $B_n(K)$-orbit of $P_w \cdot F^{\mathrm{std}}_\bullet$. -/
theorem bruhatCell_eq_borel_orbit (w : Equiv.Perm (Fin n)) :
    bruhatCell K w = MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
        (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) := by
  ext F; rw [bruhatCell_def]
  simp only [Set.mem_image, TauCeti.mem_bruhatCell_iff, MulAction.mem_orbit_iff, Subgroup.smul_def]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨⟨j, TauCeti.UpperTriangularGroup.mem_iff.2
      (TauCeti.mem_unitriangularInversionGroup_iff.1 hj).1.isUpperTriangular⟩, ?_⟩
    rw [equivQuotientUpperTriangular_mk, mul_smul]
  · rintro ⟨b, rfl⟩
    obtain ⟨j, hj, b₂, hb₂, hjb⟩ := (TauCeti.mem_doubleCoset_permutationGL_iff w).1
      (DoubleCoset.mem_doubleCoset.2 ⟨b.val, b.property, 1, one_mem _, (mul_one _).symm⟩)
    have hb₂_fix : b₂ • stdCompleteFlag K n = stdCompleteFlag K n :=
      MulAction.mem_stabilizer_iff.1 ((stabilizer_stdCompleteFlag K n).symm ▸ hb₂)
    refine ⟨QuotientGroup.mk (j * TauCeti.permutationGL (k := K) w), ⟨j, hj, rfl⟩, ?_⟩
    rw [equivQuotientUpperTriangular_mk]
    calc (j * TauCeti.permutationGL (k := K) w) • stdCompleteFlag K n
        = (j * TauCeti.permutationGL (k := K) w) • (b₂ • stdCompleteFlag K n) := by rw [hb₂_fix]
      _ = (j * TauCeti.permutationGL (k := K) w * b₂) • stdCompleteFlag K n := by rw [← mul_smul]
      _ = ((b : GL (Fin n) K) * TauCeti.permutationGL (k := K) w) • stdCompleteFlag K n := by
          rw [← hjb]
      _ = (b : GL (Fin n) K) • (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) := by
          rw [mul_smul]

private lemma finrank_permutationGL_smul_inf_stdCompleteFlag (w : Equiv.Perm (Fin n))
    (p q : Fin (n + 1)) :
    Module.finrank K ↥((TauCeti.permutationGL (k := K) w • stdCompleteFlag K n).subspace p ⊓
        (stdCompleteFlag K n).subspace q) =
      (Finset.univ.filter fun j : Fin n ↦ j.castSucc < p ∧ (w j).castSucc < q).card := by
  let S : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ (w.symm i).castSucc < p ∧ i.castSucc < q
  have hsub : (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n).subspace p ⊓
      (stdCompleteFlag K n).subspace q =
      Submodule.span K (Set.range fun i : S ↦ (Pi.single i.val (1 : K) : Fin n → K)) := by
    ext v
    have hperm (x : Fin n → K) :
        (TauCeti.permutationGL (k := K) w : Matrix (Fin n) (Fin n) K).mulVecLin x =
          x ∘ w.symm := by
      ext r; rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      have hentry (c : Fin n) :
          (TauCeti.permutationGL (k := K) w : Matrix (Fin n) (Fin n) K) r c =
            if r = w c then 1 else 0 := by
        have h1 := TauCeti.coe_mul_permutationGL_apply (k := K) (1 : GL (Fin n) K) w r c
        rw [one_mul, Units.val_one] at h1; rw [h1, Matrix.one_apply]
      simp_rw [hentry]
      rw [Finset.sum_eq_single (w.symm r)]
      · simp
      · intro c _ hc; have hne : r ≠ w c := fun h ↦ hc (by rw [h, Equiv.symm_apply_apply])
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hmem_left : v ∈ (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n).subspace p ↔
        ∀ i : Fin n, p ≤ (w.symm i).castSucc → v i = 0 := by
      rw [smul_subspace, Submodule.mem_map]; constructor
      · rintro ⟨x, hx, rfl⟩ i hi; rw [hperm]
        exact mem_stdCompleteFlag_subspace_iff.1 hx (w.symm i) hi
      · intro hv; refine ⟨v ∘ w, mem_stdCompleteFlag_subspace_iff.2 fun j hj ↦ by
          simpa using hv (w j) (by simpa using hj), ?_⟩
        rw [hperm]; ext i; simp
    have hmem_span : v ∈ Submodule.span K
        (Set.range fun i : S ↦ (Pi.single i.val (1 : K) : Fin n → K)) ↔
        ∀ i : Fin n, i ∉ S → v i = 0 := by
      constructor
      · intro hv; refine Submodule.span_induction (p := fun u _ ↦ ∀ i : Fin n, i ∉ S → u i = 0)
          (fun _ hu i hi ↦ ?_) (fun _ _ ↦ rfl)
          (fun _ _ _ _ hx hy i hi ↦ by simp [hx i hi, hy i hi])
          (fun _ _ _ hx i hi ↦ by simp [hx i hi]) hv
        obtain ⟨⟨j, hj⟩, rfl⟩ := hu
        have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
        exact Pi.single_eq_of_ne hne 1
      · intro hv
        have hdecomp : v = ∑ i ∈ S, v i • Pi.single i (1 : K) := by
          ext j; rw [Finset.sum_apply]; by_cases hj : j ∈ S
          · rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
            · intro h; exact (h hj).elim
          · rw [hv j hj]; refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
            have hne : j ≠ i := fun h ↦ hj (h ▸ hi); simp [Pi.single_eq_of_ne hne]
        rw [hdecomp]
        exact Submodule.sum_mem _ fun i hi ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    rw [Submodule.mem_inf, hmem_left, mem_stdCompleteFlag_subspace_iff, hmem_span]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt]
    exact ⟨fun ⟨h1, h2⟩ i hi ↦ hi.elim (h1 i) (h2 i),
      fun h ↦ ⟨fun i hi ↦ h i (Or.inl hi), fun i hi ↦ h i (Or.inr hi)⟩⟩
  rw [hsub, finrank_span_eq_card (by
    rw [show (fun i : S ↦ (Pi.single i.val (1 : K) : Fin n → K)) =
        (Pi.basisFun K (Fin n)) ∘ Subtype.val by funext i; simp [Pi.basisFun_apply]]
    exact (Pi.basisFun K (Fin n)).linearIndependent.comp Subtype.val Subtype.val_injective),
    Fintype.card_coe]
  refine Finset.card_bij (fun i _ ↦ w.symm i)
    (fun i hi ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; simpa using hi)
    (fun _ _ _ _ h ↦ w.symm.injective h)
    (fun j hj ↦ ⟨w j, by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; simpa using hj, by simp⟩)

/-- **Schubert rank characterization of Bruhat cells**: $F \in C_w$ iff for all $p, q$,
$\dim_K(F_p \cap F^{\mathrm{std}}_q) = |\{j < p : w(j) < q\}|$. -/
theorem mem_bruhatCell_iff_finrank_inf {w : Equiv.Perm (Fin n)}
    {F : CompleteFlag K n (Fin n → K)} : F ∈ bruhatCell K w ↔ ∀ p q : Fin (n + 1),
      Module.finrank K ↥(F.subspace p ⊓ (stdCompleteFlag K n).subspace q) =
        (Finset.univ.filter fun j : Fin n ↦ j.castSucc < p ∧ (w j).castSucc < q).card := by
  have hfwd (u : Equiv.Perm (Fin n)) (G : CompleteFlag K n (Fin n → K)) (hG : G ∈ bruhatCell K u)
      (p q : Fin (n + 1)) : Module.finrank K ↥(G.subspace p ⊓ (stdCompleteFlag K n).subspace q) =
        (Finset.univ.filter fun j : Fin n ↦ j.castSucc < p ∧ (u j).castSucc < q).card := by
    rw [bruhatCell_eq_borel_orbit, MulAction.mem_orbit_iff] at hG; obtain ⟨b, rfl⟩ := hG
    have hb_fix : (b : GL (Fin n) K) • stdCompleteFlag K n = stdCompleteFlag K n :=
      MulAction.mem_stabilizer_iff.1 ((stabilizer_stdCompleteFlag K n).symm ▸ b.property)
    let e : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
      LinearEquiv.ofLinearMap ((b : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).mulVecLin
        (((b⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)).mulVecLin
        (LinearMap.ext fun v ↦ by
          change ((b : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
            (((b⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v) = v
          rw [Matrix.mulVec_mulVec, show ((b : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
            ((b⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 from
              congrArg Units.val (mul_inv_cancel (b : GL (Fin n) K)), Matrix.one_mulVec])
        (LinearMap.ext fun v ↦ by
          change (((b⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
            (((b : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v)) = v
          rw [Matrix.mulVec_mulVec, show ((b⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
            ((b : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 from
              congrArg Units.val (inv_mul_cancel (b : GL (Fin n) K)), Matrix.one_mulVec])
    have hmap : (((TauCeti.permutationGL (k := K) u • stdCompleteFlag K n).subspace p ⊓
        (stdCompleteFlag K n).subspace q).map e.toLinearMap) =
        ((b • (TauCeti.permutationGL (k := K) u • stdCompleteFlag K n)).subspace p ⊓
          (stdCompleteFlag K n).subspace q) := by
      rw [Submodule.map_inf e.toLinearMap e.injective, show ((stdCompleteFlag K n).subspace q).map
        e.toLinearMap = (stdCompleteFlag K n).subspace q from by
        simpa [e, smul_subspace] using congrArg (fun H ↦ H.subspace q) hb_fix]; rfl
    rw [← hmap, e.finrank_map_eq]; exact finrank_permutationGL_smul_inf_stdCompleteFlag u p q
  refine ⟨hfwd w F, fun hF ↦ ?_⟩
  obtain ⟨u, hu⟩ := Set.mem_iUnion.1 (iUnion_bruhatCell_eq_univ K n ▸ Set.mem_univ F)
  have hcard (p q : Fin (n + 1)) := (hfwd u F hu p q).symm.trans (hF p q)
  have hstep (σ : Equiv.Perm (Fin n)) (a : Fin n) (q : Fin (n + 1)) :
      (Finset.univ.filter fun j : Fin n ↦ j.castSucc < a.succ ∧ (σ j).castSucc < q).card =
        (Finset.univ.filter fun j : Fin n ↦ j.castSucc < a.castSucc ∧ (σ j).castSucc < q).card +
          if (σ a).castSucc < q then 1 else 0 := by
    have hsplit : (Finset.univ.filter fun j : Fin n ↦ j.castSucc < a.succ ∧ (σ j).castSucc < q) =
        (Finset.univ.filter fun j : Fin n ↦ j.castSucc < a.castSucc ∧ (σ j).castSucc < q) ∪
          if (σ a).castSucc < q then {a} else ∅ := by
      ext j; split_ifs with hσa
      · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
        refine ⟨fun ⟨h1, h2⟩ ↦ (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1)).imp (⟨·, h2⟩) Fin.ext,
          by rintro (⟨h1, h2⟩ | rfl) <;> [exact ⟨Nat.lt_succ_of_lt h1, h2⟩;
            exact ⟨Nat.lt_succ_self _, hσa⟩]⟩
      · simp only [Finset.union_empty, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨Nat.lt_succ_of_lt h1, h2⟩⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with hlt | heq
        · exact hlt
        · exfalso; rw [show j = a from Fin.ext heq] at h2; exact hσa h2
    rw [hsplit, Finset.card_union_of_disjoint]
    · split_ifs <;> simp
    · split_ifs
      · simp only [Finset.disjoint_singleton_right, Finset.mem_filter, Finset.mem_univ,
          true_and, not_and]; exact fun h ↦ absurd h (lt_irrefl _)
      · exact Finset.disjoint_empty_right _
  have huw : u = w := Equiv.ext fun a ↦ by
    have hiff (q : Fin (n + 1)) : (u a).castSucc < q ↔ (w a).castSucc < q := by
      have h1 := hcard a.succ q; rw [hstep u a q, hstep w a q, hcard a.castSucc q] at h1
      split_ifs at h1 <;> omega
    exact le_antisymm
      (Fin.le_def.2 (Nat.le_of_lt_succ ((hiff (w a).succ).2 Fin.castSucc_lt_succ)))
      (Fin.le_def.2 (Nat.le_of_lt_succ ((hiff (u a).succ).1 Fin.castSucc_lt_succ)))
  rwa [← huw]

/-- Every Bruhat cell $C_w \subseteq \mathrm{Fl}_n(K^n)$ is Zariski locally closed. -/
theorem isLocallyClosed_bruhatCell (w : Equiv.Perm (Fin n)) :
    @IsLocallyClosed (CompleteFlag K n (Fin n → K)) (completeFlagZariskiTopology n K)
      (bruhatCell K w) := by
  let _ := completeFlagZariskiTopology n K
  let r (p q : Fin (n + 1)) :=
    (Finset.univ.filter fun j : Fin n ↦ j.castSucc < p ∧ (w j).castSucc < q).card
  refine ⟨⋂ p : Fin (n + 1), ⋂ q : Fin (n + 1),
      ({F | r p q + 1 ≤ Module.finrank K ↥(F.subspace p ⊓ (stdCompleteFlag K n).subspace q)})ᶜ,
    ⋂ p : Fin (n + 1), ⋂ q : Fin (n + 1),
      {F | r p q ≤ Module.finrank K ↥(F.subspace p ⊓ (stdCompleteFlag K n).subspace q)},
    isOpen_iInter_of_finite fun p ↦ isOpen_iInter_of_finite fun q ↦
      (isClosed_le_finrank_inf p ((stdCompleteFlag K n).subspace q) (r p q + 1)).isOpen_compl,
    isClosed_iInter fun p ↦ isClosed_iInter fun q ↦
      isClosed_le_finrank_inf p ((stdCompleteFlag K n).subspace q) (r p q), ?_⟩
  ext F; rw [mem_bruhatCell_iff_finrank_inf]
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq,
    not_le, Nat.lt_succ_iff]
  exact ⟨fun h ↦ ⟨fun p q ↦ (h p q).le, fun p q ↦ (h p q).ge⟩,
    fun ⟨h1, h2⟩ p q ↦ le_antisymm (h1 p q) (h2 p q)⟩

/-- Every translate $g \cdot C_w$ of a Bruhat cell is Zariski locally closed. -/
theorem isLocallyClosed_smul_bruhatCell (g : GL (Fin n) K) (w : Equiv.Perm (Fin n)) :
    @IsLocallyClosed (CompleteFlag K n (Fin n → K)) (completeFlagZariskiTopology n K)
      ((fun F : CompleteFlag K n (Fin n → K) ↦ g • F) '' bruhatCell K w) := by
  let _ := completeFlagZariskiTopology n K
  obtain ⟨U, Z, hU, hZ, hEq⟩ := isLocallyClosed_bruhatCell (K := K) w
  let φ := completeFlagLeftMulHomeomorph (K := K) g
  refine ⟨φ '' U, φ '' Z, φ.isOpenMap U hU, φ.isClosedMap Z hZ, ?_⟩
  rw [← Set.image_inter φ.injective, ← hEq]; rfl

/-- Concrete witness: every Bruhat cell in $\mathrm{Fl}_2(\mathbb{Q}^2)$ is locally closed. -/
theorem isLocallyClosed_bruhatCell_finTwo_rat (w : Equiv.Perm (Fin 2)) :
    @IsLocallyClosed (CompleteFlag ℚ 2 (Fin 2 → ℚ)) (completeFlagZariskiTopology 2 ℚ)
      (bruhatCell ℚ w) := isLocallyClosed_bruhatCell w

end CompleteFlagZariski
end Module.CompleteFlag

/-! ### Canonical Zariski topology on `Projectivization K (Fin n → K)` -/

namespace Projectivization
section ProjectivizationZariski
/-- The canonical Zariski topology on $\mathbb{P}(K^n)$, coinduced along $v \mapsto [v]$. -/
@[instance_reducible]
noncomputable def projectivizationZariskiTopology (n : ℕ) (K : Type*) [Field K] :
    TopologicalSpace (Projectivization K (Fin n → K)) :=
  TopologicalSpace.coinduced (fun v : {v : Fin n →
      K // v ≠ 0} ↦ Projectivization.mk K v.val v.property)
    (@instTopologicalSpaceSubtype (Fin n → K) (fun v ↦ v ≠ 0)
      (AlgebraicGeometry.affineZariskiTopology K (Fin n)))
end ProjectivizationZariski

section SchubertStrata
variable (n : ℕ) (K : Type*) [Field K]

/-- The $i$-th projective Schubert stratum $\{[v] : v_i \ne 0,\; \forall j > i,\; v_j = 0\}$. -/
def schubertStratum (i : Fin n) :
    Set (Projectivization K (Fin n → K)) :=
  {L | ∃ (v : Fin n → K) (hv : v ≠ 0),
    L = Projectivization.mk K v hv ∧ v i ≠ 0 ∧ ∀ j : Fin n, i < j → v j = 0}

variable {n K}

/-- Membership characterization for `Projectivization.schubertStratum`. -/
@[simp, grind =] theorem mk_mem_schubertStratum_iff {i : Fin n} {v : Fin n → K} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ schubertStratum n K i ↔
      v i ≠ 0 ∧ ∀ j : Fin n, i < j → v j = 0 := by
  constructor
  · rintro ⟨w, hw, heq, hwi, hwj⟩
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K v w hv hw).1 heq
    have hcv (j : Fin n) : c.val * w j = v j := by simpa [Units.smul_def] using congrFun hc j
    exact ⟨by rw [← hcv i]; exact mul_ne_zero c.ne_zero hwi,
      fun j hij ↦ by rw [← hcv j, hwj j hij, mul_zero]⟩
  · intro h; exact ⟨v, hv, rfl, h.1, h.2⟩

private lemma isOpen_coordNeZero (i : Fin n) :
    @IsOpen (Projectivization K (Fin n → K)) (projectivizationZariskiTopology n K)
      {L | ∃ (v : Fin n → K) (hv : v ≠ 0), L = Projectivization.mk K v hv ∧ v i ≠ 0} := by
  let _ := AlgebraicGeometry.affineZariskiTopology K (Fin n)
  let _ := projectivizationZariskiTopology n K
  rw [isOpen_coinduced]
  have hpre : (fun v : {v : Fin n → K // v ≠ 0} ↦ Projectivization.mk K v.val v.property) ⁻¹'
      {L | ∃ (v : Fin n → K) (hv : v ≠ 0), L = Projectivization.mk K v hv ∧ v i ≠ 0} =
      Subtype.val ⁻¹'
        (MvPolynomial.zeroLocus K (Ideal.span {(MvPolynomial.X i : MvPolynomial (Fin n) K)}))ᶜ := by
    ext ⟨v, hv⟩; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff,
      MvPolynomial.zeroLocus_span, Set.mem_singleton_iff, forall_eq, MvPolynomial.aeval_X]
    constructor
    · rintro ⟨w, hw, heq, hwi⟩
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K v w hv hw).1 heq
      have hcv : c.val * w i = v i := by simpa [Units.smul_def] using congrFun hc i
      rw [← hcv]; exact mul_ne_zero c.ne_zero hwi
    · intro hvi; exact ⟨v, hv, rfl, hvi⟩
  rw [hpre]
  exact (AlgebraicGeometry.isClosed_affineZariski_zeroLocus _).isOpen_compl.preimage
    continuous_subtypeVal

/-- For $i < j$, `schubertStratum n K j` is relatively Zariski open in
`schubertStratum n K i ∪ schubertStratum n K j`. -/
theorem exists_isOpen_inter_schubertStratum_union_of_lt {i j : Fin n} (hij : i < j) :
    ∃ U : Set (Projectivization K (Fin n → K)),
      @IsOpen (Projectivization K (Fin n → K)) (projectivizationZariskiTopology n K) U ∧
        (schubertStratum n K i ∪ schubertStratum n K j) ∩ U = schubertStratum n K j := by
  refine ⟨{L | ∃ (v : Fin n → K) (hv : v ≠ 0), L = Projectivization.mk K v hv ∧ v j ≠ 0},
    isOpen_coordNeZero j, ?_⟩
  ext L; induction L using Projectivization.ind with | h v hv =>
  simp only [Set.mem_inter_iff, Set.mem_union, mk_mem_schubertStratum_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_, hvi⟩ | hj, ⟨w, hw, heq, hwj⟩⟩
    · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K v w hv hw).1 heq
      have hcv : c.val * w j = v j := by simpa [Units.smul_def] using congrFun hc j
      exact (mul_ne_zero c.ne_zero hwj (hcv.trans (hvi j hij))).elim
    · exact hj
  · intro hj; exact ⟨Or.inr hj, ⟨v, hv, rfl, hj.1⟩⟩

/-- For any $k \in \mathrm{Fin}(n - 1)$, stratum $k + 1$ is relatively open in the union of strata
$k$ and $k + 1$. -/
theorem exists_isOpen_inter_schubertStratum_union_succ (k : Fin (n - 1)) :
    ∃ U : Set (Projectivization K (Fin n → K)),
      @IsOpen (Projectivization K (Fin n → K)) (projectivizationZariskiTopology n K) U ∧
        (schubertStratum n K ⟨k.val, by omega⟩ ∪ schubertStratum n K ⟨k.val + 1, by omega⟩) ∩ U =
          schubertStratum n K ⟨k.val + 1, by omega⟩ :=
  exists_isOpen_inter_schubertStratum_union_of_lt (Fin.lt_def.2 (Nat.lt_succ_self k.val))

end SchubertStrata
end Projectivization

/-! ### Pure-topology unique open dense orbit theorem -/

namespace AlgebraicGeometry
section UniqueOpenOrbit

private lemma exists_subset_of_isIrreducible_subset_sUnion_finite {X : Type*}
    [TopologicalSpace X] {Y : Set X} (hY : IsIrreducible Y) {S : Set (Set X)}
    (hS : S.Finite) (hclosed : ∀ Z ∈ S, IsClosed Z) (hcov : Y ⊆ ⋃₀ S) : ∃ Z ∈ S, Y ⊆ Z := by
  induction S, hS using Set.Finite.induction_on with
  | empty => rw [Set.sUnion_empty, Set.subset_empty_iff] at hcov
             exact (hY.nonempty.ne_empty hcov).elim
  | @insert Z S _ hS ih =>
    rw [Set.sUnion_insert] at hcov
    rcases isPreirreducible_iff_isClosed_union_isClosed.1 hY.isPreirreducible Z (⋃₀ S)
      (hclosed Z (Set.mem_insert Z S))
      (hS.isClosed_sUnion fun W hW ↦ hclosed W (Set.mem_insert_of_mem Z hW)) hcov with
      hYZ | hYS
    · exact ⟨Z, Set.mem_insert Z S, hYZ⟩
    · obtain ⟨W, hWS, hYW⟩ :=
        ih (fun W hW ↦ hclosed W (Set.mem_insert_of_mem Z hW)) hYS
      exact ⟨W, Set.mem_insert_of_mem Z hWS, hYW⟩

/-- Any nonempty relatively open subset $Q = Y \cap U$ of an irreducible subset $Y \subseteq X$ is
dense in $Y$ and meets every nonempty relatively open subset of $Y$. -/
theorem subset_closure_and_inter_nonempty_of_isIrreducible_of_isOpen_inter {X : Type*}
    [TopologicalSpace X] {Y Q : Set X} (hY : IsIrreducible Y) (hQ : Q.Nonempty)
    (hopen : ∃ U : Set X, IsOpen U ∧ Y ∩ U = Q) :
    Y ⊆ closure Q ∧ ∀ V : Set X, IsOpen V → (Y ∩ V).Nonempty → (Q ∩ V).Nonempty := by
  obtain ⟨U, hU, rfl⟩ := hopen
  have hmeet (V : Set X) (hV : IsOpen V) (hYV : (Y ∩ V).Nonempty) : ((Y ∩ U) ∩ V).Nonempty := by
    obtain ⟨z, hzY, hzU, hzV⟩ := hY.isPreirreducible U V hU hV hQ hYV; exact ⟨z, ⟨hzY, hzU⟩, hzV⟩
  exact ⟨fun y hy ↦ mem_closure_iff.2 fun V hV hyV ↦
    let ⟨z, hzQ, hzV⟩ := hmeet V hV ⟨y, hy, hyV⟩; ⟨z, hzV, hzQ⟩, hmeet⟩

/-- **Unique open dense orbit theorem**: if an irreducible $H$-invariant subset $Y \subseteq X$
decomposes into finitely many locally closed $H$-orbits, there is a unique relatively open
$H$-orbit $Q \subseteq Y$, which is dense in $Y$ and meets every nonempty relatively open subset
of $Y$. -/
theorem existsUnique_isOpen_orbit_of_isIrreducible_finite_isLocallyClosed
    {X H : Type*} [TopologicalSpace X] [Group H] [MulAction H X]
    {Y : Set X} (hY : IsIrreducible Y) (hinv : ∀ (h : H) {y : X}, y ∈ Y → h • y ∈ Y)
    (hfin : {MulAction.orbit H y | y ∈ Y}.Finite)
    (hlc : ∀ y ∈ Y, IsLocallyClosed (MulAction.orbit H y)) :
    ∃! Q : Set X, (∃ y ∈ Y, MulAction.orbit H y = Q) ∧ (∃ U : Set X, IsOpen U ∧ Y ∩ U = Q) ∧
      Y ⊆ closure Q ∧ ∀ V : Set X, IsOpen V → (Y ∩ V).Nonempty → (Q ∩ V).Nonempty := by
  obtain ⟨_, ⟨Q₀, ⟨y₀, hy₀, rfl⟩, rfl⟩, hYclos⟩ :=
    exists_subset_of_isIrreducible_subset_sUnion_finite hY (hfin.image closure)
      (by rintro _ ⟨_, _, rfl⟩; exact isClosed_closure) fun y hy ↦
        Set.mem_sUnion.2 ⟨closure (MulAction.orbit H y), ⟨MulAction.orbit H y, ⟨y, hy, rfl⟩, rfl⟩,
          subset_closure (MulAction.mem_orbit_self y)⟩
  obtain ⟨U₀, Z₀, hU₀, hZ₀, hQ₀eq⟩ := hlc y₀ hy₀
  have hQ₀subY : MulAction.orbit H y₀ ⊆ Y := by rintro _ ⟨h, rfl⟩; exact hinv h hy₀
  have hYZ₀ : Y ⊆ Z₀ := hYclos.trans (closure_minimal (hQ₀eq ▸ Set.inter_subset_right) hZ₀)
  have hopen₀ : Y ∩ U₀ = MulAction.orbit H y₀ :=
    subset_antisymm (fun x ⟨hxY, hxU⟩ ↦ hQ₀eq ▸ ⟨hxU, hYZ₀ hxY⟩)
      fun x hx ↦ ⟨hQ₀subY hx, (hQ₀eq ▸ hx).1⟩
  obtain ⟨hdense₀, hmeet₀⟩ := subset_closure_and_inter_nonempty_of_isIrreducible_of_isOpen_inter hY
    ⟨y₀, MulAction.mem_orbit_self y₀⟩ ⟨U₀, hU₀, hopen₀⟩
  refine ⟨MulAction.orbit H y₀, ⟨⟨y₀, hy₀, rfl⟩, ⟨U₀, hU₀, hopen₀⟩, hdense₀, hmeet₀⟩, ?_⟩
  rintro Q ⟨⟨y, _, rfl⟩, ⟨U, hU, hopen⟩, -, -⟩
  obtain ⟨z, hz₀, hzU⟩ := hmeet₀ U hU (hopen.symm ▸ ⟨y, MulAction.mem_orbit_self y⟩)
  exact (MulAction.orbit_eq_iff.2 (hopen ▸ ⟨hQ₀subY hz₀, hzU⟩)).symm.trans
    (MulAction.orbit_eq_iff.2 hz₀)

end UniqueOpenOrbit
end AlgebraicGeometry
