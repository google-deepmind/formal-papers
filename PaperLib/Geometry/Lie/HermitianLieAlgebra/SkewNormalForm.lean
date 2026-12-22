module

public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Solvable Skew-Adjoint Subalgebras and Simultaneous Real Normal Forms

Linear-algebraic normal form theory for skew-adjoint endomorphisms of finite-dimensional real
inner product spaces:

1. **Solvable skew-adjoint Lie subalgebras are abelian**
   (`PaperLib.LieAlgebra.isLieAbelian_of_isSolvable_of_skewAdjoint`): via the negative
   Hilbert--Schmidt trace pairing $(A, B) \mapsto -\mathrm{tr}(A \circ B)$ on `Module.End ℝ E`.
2. **Simultaneous real normal form for commuting skew-adjoint endomorphisms**
   (`PaperLib.LieAlgebra.exists_orthonormalBasis_skewAdjoint_family`): orthogonal block
   diagonalization into $2 \times 2$ rotation planes
   $\begin{pmatrix} 0 & -f_i \\ f_i & 0 \end{pmatrix}$ when the joint kernel is trivial.

## Main declarations

* `PaperLib.LieAlgebra.isLieAbelian_of_isSolvable_of_skewAdjoint`.
* `PaperLib.LieAlgebra.exists_orthonormalBasis_skewAdjoint_family`.

## References

* Dongmei Zhang, Fangyang Zheng, *Flat Hermitian Lie algebras are Kähler*, arXiv:2504.08512
  (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped RealInnerProductSpace

noncomputable section

namespace PaperLib.LieAlgebra

open _root_.LieAlgebra

/-! ### 1. Solvable Lie Subalgebras of Skew-Adjoint Operators -/

section SolvableSkewAdjoint

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma trace_comp_self_eq_neg_sum_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : Module.End ℝ E}
    (hA : ∀ x y : E, ⟪A x, y⟫ + ⟪x, A y⟫ = 0) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) :
    LinearMap.trace ℝ E (A ∘ₗ A) = -∑ i, ‖A (b i)‖ ^ 2 := by
  rw [LinearMap.trace_eq_sum_inner _ b, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs := hA (b i) (A (b i))
  rw [real_inner_self_eq_norm_sq] at hs
  change ⟪b i, A (A (b i))⟫ = -‖A (b i)‖ ^ 2
  linarith

private lemma eq_zero_of_trace_comp_self_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : Module.End ℝ E}
    (hA : ∀ x y : E, ⟪A x, y⟫ + ⟪x, A y⟫ = 0) (htr : LinearMap.trace ℝ E (A ∘ₗ A) = 0) :
    A = 0 := by
  let b := stdOrthonormalBasis ℝ E
  rw [trace_comp_self_eq_neg_sum_norm_sq hA b, neg_eq_zero] at htr
  have hzero : ∀ i, ‖A (b i)‖ ^ 2 = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp htr i (Finset.mem_univ i)
  refine b.toBasis.ext fun i ↦ ?_
  simpa using hzero i

private lemma trace_bracket_comp_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A B C : Module.End ℝ E) :
    LinearMap.trace ℝ E ((A ∘ₗ B - B ∘ₗ A) ∘ₗ C) =
      LinearMap.trace ℝ E (A ∘ₗ (B ∘ₗ C - C ∘ₗ B)) := by
  have h1 : (A ∘ₗ B - B ∘ₗ A) ∘ₗ C = A ∘ₗ (B ∘ₗ C) - (B ∘ₗ A) ∘ₗ C := by
    ext v; simp [LinearMap.sub_apply, LinearMap.comp_apply]
  have h2 : A ∘ₗ (B ∘ₗ C - C ∘ₗ B) = A ∘ₗ (B ∘ₗ C) - A ∘ₗ (C ∘ₗ B) := by
    ext v; simp [LinearMap.sub_apply, LinearMap.comp_apply]
  have hcyc : LinearMap.trace ℝ E ((B ∘ₗ A) ∘ₗ C) = LinearMap.trace ℝ E (A ∘ₗ (C ∘ₗ B)) := by
    rw [LinearMap.comp_assoc, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc]
  rw [h1, h2, map_sub, map_sub, hcyc]

private lemma isLieAbelian_of_derivedSeries_one_abelian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K : LieSubalgebra ℝ (Module.End ℝ E))
    (hskew : ∀ A ∈ K, ∀ x y : E, ⟪A x, y⟫ + ⟪x, A y⟫ = 0)
    (hder : IsLieAbelian (derivedSeries ℝ K 1)) :
    IsLieAbelian K := by
  have hcomm_mem : ∀ X : K, ∀ Z : derivedSeries ℝ K 1, ⁅X, (Z : K)⁆ = 0 := by
    intro X Z
    have hXZ : ⁅X, (Z : K)⁆ ∈ derivedSeries ℝ K 1 := (derivedSeries ℝ K 1).lie_mem Z.property
    let W : derivedSeries ℝ K 1 := ⟨⁅X, (Z : K)⁆, hXZ⟩
    have hZ_XZ : ⁅(Z : K), (W : K)⁆ = 0 := by
      have h0 : ⁅Z, W⁆ = 0 := LieModule.IsTrivial.trivial Z W
      exact Subtype.ext_iff.mp h0
    have htr : LinearMap.trace ℝ E (((W : K) : Module.End ℝ E) ∘ₗ
        ((W : K) : Module.End ℝ E)) = 0 := by
      have hbr1 : ((W : K) : Module.End ℝ E) =
          (X : Module.End ℝ E) ∘ₗ ((Z : K) : Module.End ℝ E) -
            ((Z : K) : Module.End ℝ E) ∘ₗ (X : Module.End ℝ E) := rfl
      have hbr2 : ((Z : K) : Module.End ℝ E) ∘ₗ ((W : K) : Module.End ℝ E) -
          ((W : K) : Module.End ℝ E) ∘ₗ ((Z : K) : Module.End ℝ E) = 0 :=
        congrArg (fun a : K ↦ (a : Module.End ℝ E)) hZ_XZ
      rw [hbr1, trace_bracket_comp_eq, ← hbr1, hbr2, LinearMap.comp_zero, map_zero]
    exact Subtype.ext (eq_zero_of_trace_comp_self_eq_zero (hskew _ (W : K).property) htr)
  have hder_bot : derivedSeries ℝ K 1 = ⊥ := by
    rw [eq_bot_iff]; intro Z hZ
    rw [LieSubmodule.mem_bot]
    have hZspan : Z ∈ Submodule.span ℝ {⁅a, b⁆ | (a : K) (b : K)} := by
      rwa [← LieAlgebra.coe_derivedSeries_one_eq]
    have htr_left : ∀ U : K, U ∈ Submodule.span ℝ {⁅a, b⁆ | (a : K) (b : K)} →
        LinearMap.trace ℝ E ((U : Module.End ℝ E) ∘ₗ (Z : Module.End ℝ E)) = 0 := by
      intro U hU
      induction hU using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨a, b, rfl⟩ := hu
        have hbr1 : ((⁅a, b⁆ : K) : Module.End ℝ E) =
            (a : Module.End ℝ E) ∘ₗ (b : Module.End ℝ E) -
              (b : Module.End ℝ E) ∘ₗ (a : Module.End ℝ E) := rfl
        have hbr2 : (b : Module.End ℝ E) ∘ₗ (Z : Module.End ℝ E) -
            (Z : Module.End ℝ E) ∘ₗ (b : Module.End ℝ E) = 0 :=
          congrArg (fun q : K ↦ (q : Module.End ℝ E)) (hcomm_mem b ⟨Z, hZ⟩)
        rw [hbr1, trace_bracket_comp_eq, hbr2, LinearMap.comp_zero, map_zero]
      | zero => simp
      | add u v _ _ hu hv =>
        change LinearMap.trace ℝ E (((u : Module.End ℝ E) + (v : Module.End ℝ E)) ∘ₗ
          (Z : Module.End ℝ E)) = 0
        rw [LinearMap.add_comp, map_add, hu, hv, add_zero]
      | smul c u _ hu =>
        change LinearMap.trace ℝ E ((c • (u : Module.End ℝ E)) ∘ₗ (Z : Module.End ℝ E)) = 0
        rw [LinearMap.smul_comp, map_smul, hu, smul_zero]
    exact Subtype.ext (eq_zero_of_trace_comp_self_eq_zero (hskew _ Z.property) (htr_left Z hZspan))
  rw [← LieAlgebra.abelian_iff_derived_one_eq_bot,
    lie_abelian_iff_equiv_lie_abelian LieIdeal.topEquiv] at hder_bot
  exact hder_bot

/-- Any solvable Lie subalgebra of skew-adjoint real linear endomorphisms of a finite-dimensional
real inner product space is abelian. -/
theorem isLieAbelian_of_isSolvable_of_skewAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K : LieSubalgebra ℝ (Module.End ℝ E))
    (hsolv : LieAlgebra.IsSolvable K)
    (hskew : ∀ A ∈ K, ∀ x y : E, ⟪A x, y⟫ + ⟪x, A y⟫ = 0) :
    IsLieAbelian K := by
  obtain ⟨n, hn⟩ := hsolv.solvable (R := ℝ) (L := K)
  have hstep : ∀ k : ℕ, IsLieAbelian (derivedSeries ℝ K k) → IsLieAbelian K := by
    intro k
    induction k with
    | zero =>
      intro h0
      exact (lie_abelian_iff_equiv_lie_abelian LieIdeal.topEquiv).mp h0
    | succ k ih =>
      intro hk1
      apply ih
      let I : LieIdeal ℝ K := derivedSeries ℝ K k
      let ι : I →ₗ⁅ℝ⁆ Module.End ℝ E := K.incl.comp (I.toLieSubalgebra.incl)
      let Ksub : LieSubalgebra ℝ (Module.End ℝ E) := ι.range
      have hKsub_skew : ∀ A ∈ Ksub, ∀ x y : E, ⟪A x, y⟫ + ⟪x, A y⟫ = 0 := by
        rintro A ⟨a, rfl⟩ x y
        exact hskew a.val.val a.val.property x y
      have heq_I : I ≃ₗ⁅ℝ⁆ Ksub :=
        LieEquiv.ofInjective ι (Subtype.val_injective.comp Subtype.val_injective)
      have hI_ab : IsLieAbelian Ksub := by
        refine isLieAbelian_of_derivedSeries_one_abelian Ksub hKsub_skew ?_
        have hI1_ab : IsLieAbelian (derivedSeries ℝ I 1) := by
          have hle : derivedSeries ℝ I 1 ≤ (derivedSeries ℝ K (k + 1)).comap I.incl := by
            rw [LieIdeal.derivedSeries_eq_derivedSeriesOfIdeal_comap]
            refine LieIdeal.comap_mono ?_
            rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
              LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
          let f : derivedSeries ℝ I 1 →ₗ⁅ℝ⁆ derivedSeries ℝ K (k + 1) :=
            { toFun := fun x ↦ ⟨x.val.val, LieIdeal.mem_comap.mp (hle x.property)⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl
              map_lie' := fun {a b} ↦ rfl }
          have hfinj : Function.Injective f := fun a b hab ↦
            Subtype.ext (Subtype.ext (congrArg (fun z : derivedSeries ℝ K (k + 1) ↦ (z : K)) hab))
          exact hfinj.isLieAbelian hk1
        let g : derivedSeries ℝ Ksub 1 →ₗ⁅ℝ⁆ derivedSeries ℝ I 1 :=
          { toFun := fun x ↦ ⟨heq_I.symm x.val, by
              have hmem := (LieIdeal.derivedSeries_map_le (f := heq_I.symm.toLieHom) 1)
                (LieIdeal.mem_map x.property)
              exact hmem⟩
            map_add' := fun a b ↦ Subtype.ext (map_add heq_I.symm a.val b.val)
            map_smul' := fun c a ↦ Subtype.ext (map_smul heq_I.symm c a.val)
            map_lie' := fun {a b} ↦ Subtype.ext (LieHom.map_lie heq_I.symm.toLieHom a.val b.val) }
        have hginj : Function.Injective g := fun a b hab ↦ by
          have hab' : heq_I.symm a.val = heq_I.symm b.val :=
            congrArg (fun z : derivedSeries ℝ I 1 ↦ (z : I)) hab
          exact Subtype.ext (heq_I.symm.injective hab')
        exact hginj.isLieAbelian hI1_ab
      exact (lie_abelian_iff_equiv_lie_abelian heq_I).mpr hI_ab
  refine hstep n ?_
  rw [hn]
  infer_instance

end SolvableSkewAdjoint

/-! ### 2. Simultaneous Real Normal Form for Commuting Skew-Adjoint Operators -/

section CommutingSkewAdjoint

private lemma isSymmetric_comp_self_of_skew {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : Module.End ℝ E}
    (hA : ∀ u v : E, ⟪A u, v⟫ + ⟪u, A v⟫ = 0) :
    (A ∘ₗ A).IsSymmetric := by
  intro u v
  have h1 := hA u (A v)
  have h2 := hA (A u) v
  change ⟪A (A u), v⟫ = ⟪u, A (A v)⟫
  linarith

private lemma isSymmetric_comp_skew_of_comm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B : Module.End ℝ E}
    (hA : ∀ u v : E, ⟪A u, v⟫ + ⟪u, A v⟫ = 0)
    (hB : ∀ u v : E, ⟪B u, v⟫ + ⟪u, B v⟫ = 0)
    (hcomm : A ∘ₗ B = B ∘ₗ A) :
    (A ∘ₗ B).IsSymmetric := by
  intro u v
  have h1 := hA (B u) v
  have h2 := hB u (A v)
  have hcomv : A (B v) = B (A v) := LinearMap.congr_fun hcomm v
  change ⟪A (B u), v⟫ = ⟪u, A (B v)⟫
  rw [hcomv]
  linarith

private lemma skew_orthogonal_invariant {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : Module.End ℝ E}
    (hA : ∀ u v : E, ⟪A u, v⟫ + ⟪u, A v⟫ = 0) {W : Submodule ℝ E}
    (hW : ∀ w ∈ W, A w ∈ W) :
    ∀ v ∈ Wᗮ, A v ∈ Wᗮ := by
  intro v hv w hw
  have h1 := hA w v
  have h2 := hv (A w) (hW w hw)
  linarith

private lemma eigenspace_invariant_of_comm {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T A : Module.End ℝ E} (hTA : T ∘ₗ A = A ∘ₗ T) (μ : ℝ) :
    ∀ v ∈ Module.End.eigenspace T μ, A v ∈ Module.End.eigenspace T μ := by
  intro v hv
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  calc
    T (A v) = (T ∘ₗ A) v := rfl
    _ = (A ∘ₗ T) v := by rw [hTA]
    _ = A (T v) := rfl
    _ = A (μ • v) := by rw [hv]
    _ = μ • A v := map_smul A μ v

private lemma exists_eigen_splitting_or_forall_scalar {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hpos : 0 < Module.finrank ℝ E)
    (T : Module.End ℝ E) (hT : T.IsSymmetric) :
    (∃ μ : ℝ, Module.End.eigenspace T μ ≠ ⊥ ∧ Module.End.eigenspace T μ ≠ ⊤) ∨
      ∃ μ : ℝ, T = μ • LinearMap.id := by
  by_cases hnt : Nontrivial E
  · have hdim : Module.finrank ℝ E = Module.finrank ℝ E := rfl
    let b := hT.eigenvectorBasis hdim
    let ev := hT.eigenvalues hdim
    let i₀ : Fin (Module.finrank ℝ E) := ⟨0, hpos⟩
    let μ := ev i₀
    have hne_bot : Module.End.eigenspace T μ ≠ ⊥ := by
      intro hbot
      have hmem : b i₀ ∈ Module.End.eigenspace T μ :=
        (hT.hasEigenvector_eigenvectorBasis hdim i₀).1
      rw [hbot, Submodule.mem_bot] at hmem
      exact (hT.hasEigenvector_eigenvectorBasis hdim i₀).2 hmem
    by_cases htop : Module.End.eigenspace T μ = ⊤
    · right; refine ⟨μ, LinearMap.ext fun v ↦ ?_⟩
      have hv : v ∈ Module.End.eigenspace T μ := htop ▸ Submodule.mem_top
      exact Module.End.mem_eigenspace_iff.mp hv
    · left; exact ⟨μ, hne_bot, htop⟩
  · exfalso
    rw [not_nontrivial_iff_subsingleton] at hnt
    have h0 : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
    omega

private lemma combine_orthonormalBasis_of_submodules {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {W : Submodule ℝ E}
    {p₁ p₂ : ℕ} (ε₁ : OrthonormalBasis (Fin (2 * p₁)) ℝ W)
    (ε₂ : OrthonormalBasis (Fin (2 * p₂)) ℝ Wᗮ) :
    ∃ ε : OrthonormalBasis (Fin (2 * (p₁ + p₂))) ℝ E,
      (∀ i : Fin p₁, (ε ⟨2 * i.val, by omega⟩ : E) = (ε₁ ⟨2 * i.val, by omega⟩ : E) ∧
        (ε ⟨2 * i.val + 1, by omega⟩ : E) = (ε₁ ⟨2 * i.val + 1, by omega⟩ : E)) ∧
      (∀ i : Fin p₂, (ε ⟨2 * (p₁ + i.val), by omega⟩ : E) = (ε₂ ⟨2 * i.val, by omega⟩ : E) ∧
        (ε ⟨2 * (p₁ + i.val) + 1, by omega⟩ : E) = (ε₂ ⟨2 * i.val + 1, by omega⟩ : E)) := by
  let v : Fin (2 * (p₁ + p₂)) → E := fun k ↦
    if hk : k.val < 2 * p₁ then (ε₁ ⟨k.val, hk⟩ : E)
    else (ε₂ ⟨k.val - 2 * p₁, by omega⟩ : E)
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hi : i.val < 2 * p₁ <;> by_cases hj : j.val < 2 * p₁
    · simp only [v, hi, hj, ↓reduceDIte]
      change ⟪ε₁ ⟨i.val, hi⟩, ε₁ ⟨j.val, hj⟩⟫ = if i = j then 1 else 0
      by_cases hij : i = j
      · subst hij; simp
      · have hij' : (⟨i.val, hi⟩ : Fin (2 * p₁)) ≠ ⟨j.val, hj⟩ := fun h ↦
          hij (Fin.ext (congrArg (fun x : Fin (2 * p₁) ↦ x.val) h))
        simp [hij, hij']
    · simp only [v, hi, hj, ↓reduceDIte]
      have hij : i ≠ j := fun h ↦ by subst h; exact hj hi
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      exact (Submodule.mem_orthogonal W _).mp (ε₂ ⟨j.val - 2 * p₁, by omega⟩).property _
        (ε₁ ⟨i.val, hi⟩).property
    · simp only [v, hi, hj, ↓reduceDIte]
      have hij : i ≠ j := fun h ↦ by subst h; exact hi hj
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), real_inner_comm]
      exact (Submodule.mem_orthogonal W _).mp (ε₂ ⟨i.val - 2 * p₁, by omega⟩).property _
        (ε₁ ⟨j.val, hj⟩).property
    · simp only [v, hi, hj, ↓reduceDIte]
      change ⟪ε₂ ⟨i.val - 2 * p₁, by omega⟩, ε₂ ⟨j.val - 2 * p₁, by omega⟩⟫ =
        if i = j then 1 else 0
      rw [ε₂.inner_eq_ite]
      split_ifs with hij1 hij2 hij2
      · rfl
      · exfalso; apply hij2; refine Fin.ext ?_
        have h1 : i.val - 2 * p₁ = j.val - 2 * p₁ := congrArg Fin.val hij1
        omega
      · exfalso; apply hij1; refine Fin.ext ?_
        have : i.val = j.val := congrArg Fin.val hij2
        dsimp; omega
      · rfl
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro x _
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := W) x
    refine Submodule.add_mem _ ?_ ?_
    · have hw₁_sum : (⟨w₁, hw₁⟩ : W) =
          ∑ i : Fin (2 * p₁), ε₁.repr ⟨w₁, hw₁⟩ i • ε₁ i := (ε₁.sum_repr ⟨w₁, hw₁⟩).symm
      have hw₁_E : w₁ = ∑ i : Fin (2 * p₁), ε₁.repr ⟨w₁, hw₁⟩ i • (ε₁ i : E) := by
        simpa using congrArg (fun z : W ↦ (z : E)) hw₁_sum
      rw [hw₁_E]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      refine Submodule.subset_span ⟨⟨i.val, by omega⟩, ?_⟩
      simp [v, i.isLt]
    · have hw₂_sum : (⟨w₂, hw₂⟩ : Wᗮ) =
          ∑ i : Fin (2 * p₂), ε₂.repr ⟨w₂, hw₂⟩ i • ε₂ i := (ε₂.sum_repr ⟨w₂, hw₂⟩).symm
      have hw₂_E : w₂ = ∑ i : Fin (2 * p₂), ε₂.repr ⟨w₂, hw₂⟩ i • (ε₂ i : E) := by
        simpa using congrArg (fun z : Wᗮ ↦ (z : E)) hw₂_sum
      rw [hw₂_E]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      refine Submodule.subset_span ⟨⟨2 * p₁ + i.val, by omega⟩, ?_⟩
      have hlt : ¬ (2 * p₁ + i.val < 2 * p₁) := by omega
      simp [v, hlt]
  let ε := OrthonormalBasis.mk hon hsp
  refine ⟨ε, fun i ↦ ?_, fun i ↦ ?_⟩
  · constructor <;>
      · rw [OrthonormalBasis.coe_mk]
        dsimp only [v]
        split_ifs with h
        · rfl
        · exfalso; omega
  · constructor
    · rw [OrthonormalBasis.coe_mk]
      dsimp only [v]
      split_ifs with h
      · exfalso; omega
      · congr 2; exact Fin.ext (by dsimp; omega)
    · rw [OrthonormalBasis.coe_mk]
      dsimp only [v]
      split_ifs with h
      · exfalso; omega
      · congr 2; exact Fin.ext (by dsimp; omega)

private lemma combine_two_dim_and_complement {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {W : Submodule ℝ E}
    (ε₁ : OrthonormalBasis (Fin 2) ℝ W) {p₂ : ℕ}
    (ε₂ : OrthonormalBasis (Fin (2 * p₂)) ℝ Wᗮ) :
    ∃ ε : OrthonormalBasis (Fin (2 * (1 + p₂))) ℝ E,
      (ε ⟨0, by omega⟩ : E) = (ε₁ ⟨0, by omega⟩ : E) ∧
      (ε ⟨1, by omega⟩ : E) = (ε₁ ⟨1, by omega⟩ : E) ∧
      (∀ i : Fin p₂, (ε ⟨2 * (1 + i.val), by omega⟩ : E) = (ε₂ ⟨2 * i.val, by omega⟩ : E) ∧
        (ε ⟨2 * (1 + i.val) + 1, by omega⟩ : E) = (ε₂ ⟨2 * i.val + 1, by omega⟩ : E)) := by
  let ε₁' : OrthonormalBasis (Fin (2 * 1)) ℝ W := ε₁.reindex (finCongr rfl)
  obtain ⟨ε, h1, h2⟩ := combine_orthonormalBasis_of_submodules (W := W) ε₁' ε₂
  refine ⟨ε, ?_, ?_, h2⟩
  · simpa [ε₁'] using (h1 ⟨0, by omega⟩).1
  · simpa [ε₁'] using (h1 ⟨0, by omega⟩).2

private lemma two_dim_orthonormalBasis_of_complex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {J : Module.End ℝ E}
    (hJskew : ∀ u v : E, ⟪J u, v⟫ + ⟪u, J v⟫ = 0)
    (hJsq : J ∘ₗ J = -LinearMap.id) {e₀ : E} (he₀ : ‖e₀‖ = 1) :
    let W := Submodule.span ℝ {e₀, J e₀}
    ∃ ε : OrthonormalBasis (Fin 2) ℝ W,
      (ε 0 : E) = e₀ ∧ (ε 1 : E) = J e₀ := by
  intro W
  have he₀_sq : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀]; norm_num
  have horth : ⟪e₀, J e₀⟫ = 0 := by linarith [hJskew e₀ e₀, real_inner_comm (J e₀) e₀]
  have hJe₀_sq : ⟪J e₀, J e₀⟫ = 1 := by
    have h1 := hJskew e₀ (J e₀)
    have hJJ : J (J e₀) = -e₀ := by
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJsq e₀
    rw [hJJ, inner_neg_right, he₀_sq] at h1
    linarith
  have hmem0 : e₀ ∈ W := Submodule.subset_span (Set.mem_insert _ _)
  have hmem1 : J e₀ ∈ W := Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let v : Fin 2 → W := ![⟨e₀, hmem0⟩, ⟨J e₀, hmem1⟩]
  have hon_W : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j
    · change ⟪e₀, e₀⟫ = 1; exact he₀_sq
    · change ⟪e₀, J e₀⟫ = 0; exact horth
    · change ⟪J e₀, e₀⟫ = 0; rw [real_inner_comm]; exact horth
    · change ⟪J e₀, J e₀⟫ = 1; exact hJe₀_sq
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rintro ⟨x, hx⟩ _
    have hx' : x ∈ Submodule.span ℝ {e₀, J e₀} := hx
    rw [Submodule.mem_span_pair] at hx'
    obtain ⟨a, b, rfl⟩ := hx'
    have hsm1 : a • (⟨e₀, hmem0⟩ : W) + b • (⟨J e₀, hmem1⟩ : W) =
        ⟨a • e₀ + b • J e₀, Submodule.add_mem _ (Submodule.smul_mem _ a hmem0)
          (Submodule.smul_mem _ b hmem1)⟩ := rfl
    rw [← hsm1]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ b (Submodule.subset_span ⟨1, rfl⟩))
  let ε := OrthonormalBasis.mk hon_W hsp
  refine ⟨ε, ?_, ?_⟩
  · simp [ε, OrthonormalBasis.coe_mk, v]
  · simp [ε, OrthonormalBasis.coe_mk, v]

private lemma combine_linearMaps {H : Type*} [AddCommGroup H] [Module ℝ H] {p₁ p₂ : ℕ}
    (f₁ : H →ₗ[ℝ] (Fin p₁ → ℝ)) (f₂ : H →ₗ[ℝ] (Fin p₂ → ℝ)) :
    ∃ f : H →ₗ[ℝ] (Fin (p₁ + p₂) → ℝ),
      (∀ x : H, ∀ i : Fin p₁, f x ⟨i.val, by omega⟩ = f₁ x i) ∧
      (∀ x : H, ∀ i : Fin p₂, f x ⟨p₁ + i.val, by omega⟩ = f₂ x i) := by
  let f : H →ₗ[ℝ] (Fin (p₁ + p₂) → ℝ) :=
    { toFun := fun x j ↦ if hj : j.val < p₁ then f₁ x ⟨j.val, hj⟩ else f₂ x ⟨j.val - p₁, by omega⟩
      map_add' := fun x y ↦ by
        ext j; dsimp only [Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext j; dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp }
  refine ⟨f, fun x i ↦ ?_, fun x i ↦ ?_⟩
  · change (if hj : i.val < p₁ then f₁ x ⟨i.val, hj⟩ else f₂ x ⟨i.val - p₁, by omega⟩) = f₁ x i
    split_ifs with h
    · rfl
    · exact absurd i.isLt h
  · change (if hj : p₁ + i.val < p₁ then f₁ x ⟨p₁ + i.val, hj⟩
      else f₂ x ⟨p₁ + i.val - p₁, by omega⟩) = f₂ x i
    split_ifs with h
    · exfalso; omega
    · have : (⟨p₁ + i.val - p₁, by omega⟩ : Fin p₂) = i := Fin.ext (by dsimp; omega)
      rw [this]

private lemma exists_orthonormalBasis_skewAdjoint_family_aux :
    ∀ n : ℕ, ∀ {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H],
      Module.finrank ℝ E ≤ n →
      ∀ (ρ : H →ₗ[ℝ] Module.End ℝ E),
      (∀ x : H, ∀ u v : E, ⟪ρ x u, v⟫ + ⟪u, ρ x v⟫ = 0) →
      (∀ x y : H, ρ x ∘ₗ ρ y = ρ y ∘ₗ ρ x) →
      (∀ v : E, (∀ x : H, ρ x v = 0) → v = 0) →
      ∃ (p : ℕ) (ε : OrthonormalBasis (Fin (2 * p)) ℝ E) (f : H →ₗ[ℝ] (Fin p → ℝ)),
        (∀ i : Fin p, ∃ x : H, f x i ≠ 0) ∧
        ∀ (x : H) (i : Fin p),
          ρ x (ε ⟨2 * i.val, by omega⟩) = f x i • ε ⟨2 * i.val + 1, by omega⟩ ∧
          ρ x (ε ⟨2 * i.val + 1, by omega⟩) = -(f x i) • ε ⟨2 * i.val, by omega⟩ := by
  intro n
  induction n with
  | zero =>
    intro E H _ _ _ _ _ _ hle ρ _ _ _
    have h0 : Module.finrank ℝ E = 0 := by omega
    have : Subsingleton E := Module.finrank_zero_iff.mp h0
    let v : Fin (2 * 0) → E := Fin.elim0
    have hon : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]; intro i; exact Fin.elim0 i
    have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := fun x _ ↦ by
      rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _
    refine ⟨0, OrthonormalBasis.mk hon hsp, 0, fun i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩
  | succ n ih =>
    intro E H _ _ _ _ _ _ hle ρ hskew hcomm hker
    by_cases h0 : Module.finrank ℝ E = 0
    · exact ih (by omega) ρ hskew hcomm hker
    have hpos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero h0
    have : Nontrivial E := Module.finrank_pos_iff.mp hpos
    have split_by_subspace : ∀ (W : Submodule ℝ E), W ≠ ⊥ → W ≠ ⊤ →
        (∀ x : H, ∀ w ∈ W, ρ x w ∈ W) →
        ∃ (p : ℕ) (ε : OrthonormalBasis (Fin (2 * p)) ℝ E) (f : H →ₗ[ℝ] (Fin p → ℝ)),
          (∀ i : Fin p, ∃ x : H, f x i ≠ 0) ∧
          ∀ (x : H) (i : Fin p),
            ρ x (ε ⟨2 * i.val, by omega⟩) = f x i • ε ⟨2 * i.val + 1, by omega⟩ ∧
            ρ x (ε ⟨2 * i.val + 1, by omega⟩) = -(f x i) • ε ⟨2 * i.val, by omega⟩ := by
      intro W hWbot hWtop hWinv
      have hW_orth_inv : ∀ x : H, ∀ v ∈ Wᗮ, ρ x v ∈ Wᗮ := fun x ↦
        skew_orthogonal_invariant (hskew x) (hWinv x)
      let ρ₁ : H →ₗ[ℝ] Module.End ℝ W :=
        { toFun := fun x ↦ (ρ x).restrict (hWinv x)
          map_add' := fun x y ↦ by ext ⟨w, hw⟩; simp
          map_smul' := fun c x ↦ by ext ⟨w, hw⟩; simp }
      let ρ₂ : H →ₗ[ℝ] Module.End ℝ Wᗮ :=
        { toFun := fun x ↦ (ρ x).restrict (hW_orth_inv x)
          map_add' := fun x y ↦ by ext ⟨w, hw⟩; simp
          map_smul' := fun c x ↦ by ext ⟨w, hw⟩; simp }
      have hdim_sum := Submodule.finrank_add_finrank_orthogonal W
      have hdimW_pos : 0 < Module.finrank ℝ W :=
        Nat.pos_of_ne_zero fun h ↦ hWbot (Submodule.finrank_eq_zero.mp h)
      have hdimW_orth_pos : 0 < Module.finrank ℝ Wᗮ :=
        Nat.pos_of_ne_zero fun h ↦
          hWtop ((Submodule.orthogonal_eq_bot_iff.mp (Submodule.finrank_eq_zero.mp h)))
      have hle1 : Module.finrank ℝ W ≤ n := by omega
      have hle2 : Module.finrank ℝ Wᗮ ≤ n := by omega
      obtain ⟨p₁, ε₁, f₁, hf₁_ne, hf₁⟩ := ih hle1 ρ₁
        (fun x u v ↦ hskew x u.val v.val)
        (fun x y ↦ by ext ⟨w, hw⟩; exact LinearMap.congr_fun (hcomm x y) w)
        (fun v hv ↦ Subtype.ext (hker v.val fun x ↦ congrArg Subtype.val (hv x)))
      obtain ⟨p₂, ε₂, f₂, hf₂_ne, hf₂⟩ := ih hle2 ρ₂
        (fun x u v ↦ hskew x u.val v.val)
        (fun x y ↦ by ext ⟨w, hw⟩; exact LinearMap.congr_fun (hcomm x y) w)
        (fun v hv ↦ Subtype.ext (hker v.val fun x ↦ congrArg Subtype.val (hv x)))
      obtain ⟨ε, hε1, hε2⟩ := combine_orthonormalBasis_of_submodules ε₁ ε₂
      obtain ⟨f, hf1, hf2⟩ := combine_linearMaps f₁ f₂
      refine ⟨p₁ + p₂, ε, f, fun i ↦ ?_, fun x i ↦ ?_⟩
      · by_cases hi : i.val < p₁
        · obtain ⟨x, hx⟩ := hf₁_ne ⟨i.val, hi⟩
          refine ⟨x, ?_⟩
          have hi' : i = ⟨i.val, by omega⟩ := Fin.ext rfl
          rw [hi', hf1 x ⟨i.val, hi⟩]; exact hx
        · obtain ⟨x, hx⟩ := hf₂_ne ⟨i.val - p₁, by omega⟩
          refine ⟨x, ?_⟩
          have hi' : i = ⟨p₁ + (i.val - p₁), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi', hf2 x ⟨i.val - p₁, by omega⟩]; exact hx
      · by_cases hi : i.val < p₁
        · obtain ⟨ha, hb⟩ := hε1 ⟨i.val, hi⟩
          obtain ⟨hfa, hfb⟩ := hf₁ x ⟨i.val, hi⟩
          have hfa' : ρ x (ε₁ ⟨2 * i.val, by omega⟩ : E) =
              f₁ x ⟨i.val, hi⟩ • (ε₁ ⟨2 * i.val + 1, by omega⟩ : E) := by
            simpa [ρ₁] using congrArg Subtype.val hfa
          have hfb' : ρ x (ε₁ ⟨2 * i.val + 1, by omega⟩ : E) =
              -(f₁ x ⟨i.val, hi⟩) • (ε₁ ⟨2 * i.val, by omega⟩ : E) := by
            simpa [ρ₁] using congrArg Subtype.val hfb
          have hfeq : f x i = f₁ x ⟨i.val, hi⟩ := by
            have hi' : i = ⟨(⟨i.val, hi⟩ : Fin p₁).val, by omega⟩ := Fin.ext rfl
            calc
              f x i = f x ⟨(⟨i.val, hi⟩ : Fin p₁).val, by omega⟩ := congrArg (f x) hi'
              _ = f₁ x ⟨i.val, hi⟩ := hf1 x ⟨i.val, hi⟩
          rw [show (⟨2 * i.val, by omega⟩ : Fin (2 * (p₁ + p₂))) =
              ⟨2 * (⟨i.val, hi⟩ : Fin p₁).val, by omega⟩ from rfl,
            show (⟨2 * i.val + 1, by omega⟩ : Fin (2 * (p₁ + p₂))) =
              ⟨2 * (⟨i.val, hi⟩ : Fin p₁).val + 1, by omega⟩ from rfl,
            ha, hb, hfa', hfb', hfeq]
          exact ⟨rfl, rfl⟩
        · obtain ⟨ha, hb⟩ := hε2 ⟨i.val - p₁, by omega⟩
          obtain ⟨hfa, hfb⟩ := hf₂ x ⟨i.val - p₁, by omega⟩
          have hfa' : ρ x (ε₂ ⟨2 * (i.val - p₁), by omega⟩ : E) =
              f₂ x ⟨i.val - p₁, by omega⟩ • (ε₂ ⟨2 * (i.val - p₁) + 1, by omega⟩ : E) := by
            simpa [ρ₂] using congrArg Subtype.val hfa
          have hfb' : ρ x (ε₂ ⟨2 * (i.val - p₁) + 1, by omega⟩ : E) =
              -(f₂ x ⟨i.val - p₁, by omega⟩) • (ε₂ ⟨2 * (i.val - p₁), by omega⟩ : E) := by
            simpa [ρ₂] using congrArg Subtype.val hfb
          have ha' : (ε ⟨2 * i.val, by omega⟩ : E) =
              (ε₂ ⟨2 * (i.val - p₁), by omega⟩ : E) := by
            rw [show (⟨2 * i.val, by omega⟩ : Fin (2 * (p₁ + p₂))) =
              ⟨2 * (p₁ + (i.val - p₁)), by omega⟩ from Fin.ext (by dsimp; omega)]
            exact ha
          have hb' : (ε ⟨2 * i.val + 1, by omega⟩ : E) =
              (ε₂ ⟨2 * (i.val - p₁) + 1, by omega⟩ : E) := by
            rw [show (⟨2 * i.val + 1, by omega⟩ : Fin (2 * (p₁ + p₂))) =
              ⟨2 * (p₁ + (i.val - p₁)) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
            exact hb
          have hfeq : f x i = f₂ x ⟨i.val - p₁, by omega⟩ := by
            have hi' : i = ⟨p₁ + (i.val - p₁), by omega⟩ := Fin.ext (by dsimp; omega)
            calc
              f x i = f x ⟨p₁ + (i.val - p₁), by omega⟩ := congrArg (f x) hi'
              _ = f₂ x ⟨i.val - p₁, by omega⟩ := hf2 x ⟨i.val - p₁, by omega⟩
          rw [ha', hb', hfa', hfb', hfeq]
          exact ⟨rfl, rfl⟩
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
    have hx₀ : ∃ x₀ : H, ρ x₀ v₀ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hv₀ (hker v₀ hnone)
    obtain ⟨x₀, hx₀v₀⟩ := hx₀
    let T₀ : Module.End ℝ E := ρ x₀ ∘ₗ ρ x₀
    have hT₀ : T₀.IsSymmetric := isSymmetric_comp_self_of_skew (hskew x₀)
    rcases exists_eigen_splitting_or_forall_scalar hpos T₀ hT₀ with
      ⟨μ, hWbot, hWtop⟩ | ⟨μ₀, hT₀_scalar⟩
    · refine split_by_subspace (Module.End.eigenspace T₀ μ) hWbot hWtop fun x ↦ ?_
      apply eigenspace_invariant_of_comm
      have hc := hcomm x₀ x
      calc
        T₀ ∘ₗ ρ x = ρ x₀ ∘ₗ (ρ x₀ ∘ₗ ρ x) := LinearMap.comp_assoc _ _ _
        _ = ρ x₀ ∘ₗ (ρ x ∘ₗ ρ x₀) := by rw [hc]
        _ = (ρ x₀ ∘ₗ ρ x) ∘ₗ ρ x₀ := (LinearMap.comp_assoc _ _ _).symm
        _ = (ρ x ∘ₗ ρ x₀) ∘ₗ ρ x₀ := by rw [← hc]
        _ = ρ x ∘ₗ T₀ := LinearMap.comp_assoc _ _ _
    · have hμ₀_neg : μ₀ < 0 := by
        have hT₀v₀ : T₀ v₀ = μ₀ • v₀ := by
          simpa using LinearMap.congr_fun hT₀_scalar v₀
        have h1 : ⟪T₀ v₀, v₀⟫ = -‖ρ x₀ v₀‖ ^ 2 := by
          have hs := hskew x₀ (ρ x₀ v₀) v₀
          rw [real_inner_self_eq_norm_sq] at hs
          change ⟪ρ x₀ (ρ x₀ v₀), v₀⟫ = -‖ρ x₀ v₀‖ ^ 2
          linarith
        have h2 : ⟪T₀ v₀, v₀⟫ = μ₀ * ‖v₀‖ ^ 2 := by
          rw [hT₀v₀, real_inner_smul_left, real_inner_self_eq_norm_sq]
        have hpos1 : 0 < ‖ρ x₀ v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀v₀)
        have : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀)
        nlinarith
      let c : ℝ := Real.sqrt (-μ₀)
      have hc_sq : c ^ 2 = -μ₀ := Real.sq_sqrt (by linarith)
      let J₀ : Module.End ℝ E := c⁻¹ • ρ x₀
      have hJ₀_sq : J₀ ∘ₗ J₀ = -LinearMap.id := by
        ext v
        have hT₀v : ρ x₀ (ρ x₀ v) = μ₀ • v := by
          simpa [T₀] using LinearMap.congr_fun hT₀_scalar v
        simp only [J₀, LinearMap.comp_apply, LinearMap.smul_apply, map_smul, hT₀v,
          smul_smul, LinearMap.neg_apply, LinearMap.id_apply]
        have hcoeff : c⁻¹ * (c⁻¹ * μ₀) = -1 := by
          calc
            c⁻¹ * (c⁻¹ * μ₀) = (c ^ 2)⁻¹ * μ₀ := by ring
            _ = (-μ₀)⁻¹ * μ₀ := by rw [hc_sq]
            _ = -1 := by field_simp [hμ₀_neg.ne]
        rw [hcoeff, neg_one_smul]
      have hJ₀_skew : ∀ u v : E, ⟪J₀ u, v⟫ + ⟪u, J₀ v⟫ = 0 := fun u v ↦ by
        simp only [J₀, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
        have hs := hskew x₀ u v
        have heq : c⁻¹ * ⟪ρ x₀ u, v⟫ + c⁻¹ * ⟪u, ρ x₀ v⟫ =
            c⁻¹ * (⟪ρ x₀ u, v⟫ + ⟪u, ρ x₀ v⟫) := by ring
        rw [heq, hs, mul_zero]
      have hJ₀_comm : ∀ x : H, ρ x ∘ₗ J₀ = J₀ ∘ₗ ρ x := fun x ↦ by
        ext v
        simp only [J₀, LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
        congr 1
        exact LinearMap.congr_fun (hcomm x x₀) v
      let S : H →ₗ[ℝ] Module.End ℝ E :=
        { toFun := fun x ↦ ρ x ∘ₗ J₀
          map_add' := fun x y ↦ by ext v; simp [map_add]
          map_smul' := fun r x ↦ by ext v; simp }
      have hS_symm : ∀ x : H, (S x).IsSymmetric := fun x ↦
        isSymmetric_comp_skew_of_comm (hskew x) hJ₀_skew (hJ₀_comm x)
      have hS_comm : ∀ x y : H, S x ∘ₗ ρ y = ρ y ∘ₗ S x := fun x y ↦ by
        calc
          (ρ x ∘ₗ J₀) ∘ₗ ρ y = ρ x ∘ₗ (J₀ ∘ₗ ρ y) := LinearMap.comp_assoc _ _ _
          _ = ρ x ∘ₗ (ρ y ∘ₗ J₀) := by rw [← hJ₀_comm y]
          _ = (ρ x ∘ₗ ρ y) ∘ₗ J₀ := (LinearMap.comp_assoc _ _ _).symm
          _ = (ρ y ∘ₗ ρ x) ∘ₗ J₀ := by rw [hcomm x y]
          _ = ρ y ∘ₗ (ρ x ∘ₗ J₀) := LinearMap.comp_assoc _ _ _
      by_cases hsplit : ∃ x : H, ∃ μ : ℝ,
          Module.End.eigenspace (S x) μ ≠ ⊥ ∧ Module.End.eigenspace (S x) μ ≠ ⊤
      · obtain ⟨x₁, μ₁, hWbot, hWtop⟩ := hsplit
        exact split_by_subspace (Module.End.eigenspace (S x₁) μ₁) hWbot hWtop fun y ↦
          eigenspace_invariant_of_comm (hS_comm x₁ y) μ₁
      · push Not at hsplit
        have hscalar : ∀ x : H, ∃ μ : ℝ, S x = μ • LinearMap.id := fun x ↦ by
          rcases exists_eigen_splitting_or_forall_scalar hpos (S x) (hS_symm x) with
            ⟨μ, h1, h2⟩ | hsc
          · exact absurd (hsplit x μ h1) h2
          · exact hsc
        let e₀ : E := ‖v₀‖⁻¹ • v₀
        have he₀_norm : ‖e₀‖ = 1 := norm_smul_inv_norm hv₀
        let g : H →ₗ[ℝ] ℝ :=
          { toFun := fun x ↦ -⟪e₀, S x e₀⟫
            map_add' := fun x y ↦ by simp [S, inner_add_right]; ring
            map_smul' := fun r x ↦ by simp [S, real_inner_smul_right] }
        have hρ_eq : ∀ x : H, ρ x = g x • J₀ := fun x ↦ by
          obtain ⟨μ, hμ⟩ := hscalar x
          have hg_eq : g x = -μ := by
            have hSe₀ : S x e₀ = μ • e₀ := by simpa using LinearMap.congr_fun hμ e₀
            simp only [g, LinearMap.coe_mk, AddHom.coe_mk, hSe₀, real_inner_smul_right,
              real_inner_self_eq_norm_sq, he₀_norm, one_pow, mul_one]
          ext v
          have hSJv := congrArg (ρ x) (show J₀ (J₀ v) = -v by
            simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ₀_sq v)
          have h1 : ρ x (J₀ (J₀ v)) = μ • J₀ v := by
            simpa [S] using LinearMap.congr_fun hμ (J₀ v)
          rw [map_neg] at hSJv
          have h2 : -ρ x v = μ • J₀ v := hSJv.symm.trans h1
          have h3 : ρ x v = (-μ) • J₀ v := by
            have := congrArg Neg.neg h2
            simpa [neg_smul] using this
          rw [h3, hg_eq]; rfl
        let W : Submodule ℝ E := Submodule.span ℝ {e₀, J₀ e₀}
        have hWinv : ∀ x : H, ∀ w ∈ W, ρ x w ∈ W := by
          intro x w hw
          rw [Submodule.mem_span_pair] at hw
          obtain ⟨a, b, rfl⟩ := hw
          have hJJ : J₀ (J₀ e₀) = -e₀ := by
            simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ₀_sq e₀
          have heq : ρ x (a • e₀ + b • J₀ e₀) = (-b * g x) • e₀ + (a * g x) • J₀ e₀ := by
            have hJJ' : J₀ (J₀ e₀) = -e₀ := hJJ
            have h1 := hρ_eq x
            calc
              ρ x (a • e₀ + b • J₀ e₀) = (g x • J₀) (a • e₀ + b • J₀ e₀) := by rw [h1]
              _ = g x • (a • J₀ e₀ + b • J₀ (J₀ e₀)) := by
                simp only [LinearMap.smul_apply, map_add, map_smul]; module
              _ = g x • (a • J₀ e₀ + b • (-e₀)) := by rw [hJJ']
              _ = (-b * g x) • e₀ + (a * g x) • J₀ e₀ := by module
          rw [heq]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span
              (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        have hW_orth_inv : ∀ x : H, ∀ w ∈ Wᗮ, ρ x w ∈ Wᗮ := fun x ↦
          skew_orthogonal_invariant (hskew x) (hWinv x)
        let ρ₂ : H →ₗ[ℝ] Module.End ℝ Wᗮ :=
          { toFun := fun x ↦ (ρ x).restrict (hW_orth_inv x)
            map_add' := fun x y ↦ by ext ⟨w, hw⟩; simp
            map_smul' := fun r x ↦ by ext ⟨w, hw⟩; simp }
        have hdimW_pos : 0 < Module.finrank ℝ W := by
          apply Nat.pos_of_ne_zero
          intro hW0
          have he₀0 : e₀ = 0 := by
            have hbot := Submodule.finrank_eq_zero.mp hW0
            have hm : e₀ ∈ W := Submodule.subset_span (Set.mem_insert _ _)
            rwa [hbot, Submodule.mem_bot] at hm
          rw [he₀0, norm_zero] at he₀_norm
          norm_num at he₀_norm
        have hdim_sum := Submodule.finrank_add_finrank_orthogonal W
        have hle2 : Module.finrank ℝ Wᗮ ≤ n := by omega
        obtain ⟨p₂, ε₂, f₂, hf₂_ne, hf₂⟩ := ih hle2 ρ₂
          (fun x u v ↦ hskew x u.val v.val)
          (fun x y ↦ by ext ⟨w, hw⟩; exact LinearMap.congr_fun (hcomm x y) w)
          (fun v hv ↦ Subtype.ext (hker v.val fun x ↦ congrArg Subtype.val (hv x)))
        obtain ⟨ε₁, hε₁0, hε₁1⟩ := two_dim_orthonormalBasis_of_complex hJ₀_skew hJ₀_sq he₀_norm
        obtain ⟨ε, hε0, hε1, hε2⟩ := combine_two_dim_and_complement ε₁ ε₂
        let f₁ : H →ₗ[ℝ] (Fin 1 → ℝ) :=
          { toFun := fun x _ ↦ g x
            map_add' := fun x y ↦ by ext; simp
            map_smul' := fun r x ↦ by ext; simp }
        obtain ⟨f, hf1, hf2'⟩ := combine_linearMaps f₁ f₂
        refine ⟨1 + p₂, ε, f, fun i ↦ ?_, fun x i ↦ ?_⟩
        · by_cases hi : i.val = 0
          · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
            refine ⟨x₀, ?_⟩
            rw [hi0, hf1 x₀ ⟨0, by omega⟩]
            change g x₀ ≠ 0
            intro hg0
            have hρ0 := hρ_eq x₀
            rw [hg0, zero_smul] at hρ0
            have hv0' : ρ x₀ v₀ = 0 := by rw [hρ0]; rfl
            exact hx₀v₀ hv0'
          · obtain ⟨x, hx⟩ := hf₂_ne ⟨i.val - 1, by omega⟩
            refine ⟨x, ?_⟩
            have hfeq : f x i = f₂ x ⟨i.val - 1, by omega⟩ := by
              have hi' : i = ⟨1 + (i.val - 1), by omega⟩ := Fin.ext (by dsimp; omega)
              calc
                f x i = f x ⟨1 + (i.val - 1), by omega⟩ := congrArg (f x) hi'
                _ = f₂ x ⟨i.val - 1, by omega⟩ := hf2' x ⟨i.val - 1, by omega⟩
            rw [hfeq]; exact hx
        · by_cases hi : i.val = 0
          · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
            have ha0 : (⟨2 * i.val, by omega⟩ : Fin (2 * (1 + p₂))) = ⟨0, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hb0 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * (1 + p₂))) = ⟨1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hJJ : J₀ (J₀ e₀) = -e₀ := by
              simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ₀_sq e₀
            have hε0' : (ε ⟨0, by omega⟩ : E) = e₀ := by
              rw [hε0]; exact hε₁0
            have hε1' : (ε ⟨1, by omega⟩ : E) = J₀ e₀ := by
              rw [hε1]; exact hε₁1
            have hfg : f x i = g x := by
              calc
                f x i = f x ⟨(⟨0, by omega⟩ : Fin 1).val, by omega⟩ := congrArg (f x) hi0
                _ = f₁ x ⟨0, by omega⟩ := hf1 x ⟨0, by omega⟩
                _ = g x := rfl
            rw [ha0, hb0, hε0', hε1', hfg]
            constructor
            · rw [hρ_eq x, LinearMap.smul_apply]
            · rw [hρ_eq x, LinearMap.smul_apply, hJJ, smul_neg, neg_smul]
          · obtain ⟨ha, hb⟩ := hε2 ⟨i.val - 1, by omega⟩
            obtain ⟨hfa, hfb⟩ := hf₂ x ⟨i.val - 1, by omega⟩
            have hfa' : ρ x (ε₂ ⟨2 * (i.val - 1), by omega⟩ : E) =
                f₂ x ⟨i.val - 1, by omega⟩ • (ε₂ ⟨2 * (i.val - 1) + 1, by omega⟩ : E) := by
              simpa [ρ₂] using congrArg Subtype.val hfa
            have hfb' : ρ x (ε₂ ⟨2 * (i.val - 1) + 1, by omega⟩ : E) =
                -(f₂ x ⟨i.val - 1, by omega⟩) • (ε₂ ⟨2 * (i.val - 1), by omega⟩ : E) := by
              simpa [ρ₂] using congrArg Subtype.val hfb
            have ha' : (ε ⟨2 * i.val, by omega⟩ : E) =
                (ε₂ ⟨2 * (i.val - 1), by omega⟩ : E) := by
              rw [show (⟨2 * i.val, by omega⟩ : Fin (2 * (1 + p₂))) =
                ⟨2 * (1 + (i.val - 1)), by omega⟩ from Fin.ext (by dsimp; omega)]
              exact ha
            have hb' : (ε ⟨2 * i.val + 1, by omega⟩ : E) =
                (ε₂ ⟨2 * (i.val - 1) + 1, by omega⟩ : E) := by
              rw [show (⟨2 * i.val + 1, by omega⟩ : Fin (2 * (1 + p₂))) =
                ⟨2 * (1 + (i.val - 1)) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
              exact hb
            have hfeq : f x i = f₂ x ⟨i.val - 1, by omega⟩ := by
              have hi' : i = ⟨1 + (i.val - 1), by omega⟩ := Fin.ext (by dsimp; omega)
              calc
                f x i = f x ⟨1 + (i.val - 1), by omega⟩ := congrArg (f x) hi'
                _ = f₂ x ⟨i.val - 1, by omega⟩ := hf2' x ⟨i.val - 1, by omega⟩
            rw [ha', hb', hfa', hfb', hfeq]
            exact ⟨rfl, rfl⟩

/-- **Simultaneous real normal form for commuting skew-adjoint endomorphisms**: given a linear
family `ρ : H →ₗ[ℝ] Module.End ℝ E` of pairwise commuting skew-adjoint operators on a
finite-dimensional real inner product space `E` with trivial joint kernel, there exists an
orthonormal basis `ε` of `E` of length `2 * p` and a linear weight map `f : H →ₗ[ℝ] (Fin p → ℝ)`
with every component nonzero such that `ρ x` acts on each `(ε_{2i}, ε_{2i+1})` plane as a
$2 \times 2$ rotation matrix with weight `f x i`. -/
theorem exists_orthonormalBasis_skewAdjoint_family {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [AddCommGroup H] [Module ℝ H]
    [FiniteDimensional ℝ H] (ρ : H →ₗ[ℝ] Module.End ℝ E)
    (hskew : ∀ x : H, ∀ u v : E, ⟪ρ x u, v⟫ + ⟪u, ρ x v⟫ = 0)
    (hcomm : ∀ x y : H, ρ x ∘ₗ ρ y = ρ y ∘ₗ ρ x)
    (hker : ∀ v : E, (∀ x : H, ρ x v = 0) → v = 0) :
    ∃ (p : ℕ) (ε : OrthonormalBasis (Fin (2 * p)) ℝ E) (f : H →ₗ[ℝ] (Fin p → ℝ)),
      (∀ i : Fin p, ∃ x : H, f x i ≠ 0) ∧
      ∀ (x : H) (i : Fin p),
        ρ x (ε ⟨2 * i.val, by omega⟩) = f x i • ε ⟨2 * i.val + 1, by omega⟩ ∧
        ρ x (ε ⟨2 * i.val + 1, by omega⟩) = -(f x i) • ε ⟨2 * i.val, by omega⟩ :=
  exists_orthonormalBasis_skewAdjoint_family_aux (Module.finrank ℝ E) le_rfl ρ hskew hcomm hker

end CommutingSkewAdjoint

end PaperLib.LieAlgebra
