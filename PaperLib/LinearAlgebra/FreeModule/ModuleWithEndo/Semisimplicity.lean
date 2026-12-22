module

public import PaperLib.LinearAlgebra.FreeModule.ModuleWithEndo.Kronecker
public import PaperLib.LinearAlgebra.FreeModule.ModuleWithEndo.SplitSpectrum

import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Multiplicative Split Spectrum and Semisimplicity Inheritance

This module establishes multiplicativity of eigenvalues and preservation of upper-triangular split
spectrum under Kronecker tensor products, products, and bounded-support direct sums, together with
the eigenspace-span characterization and inheritance properties of semisimplicity:
1. Over any commutative ring $R$, semisimplicity of endomorphisms on subsingleton modules, scalar
   multiples of the identity on free modules, binary products (`isSemisimple_prodObj`), and
   multiplicative Kronecker tensor products (`isSemisimple_kroneckerTensorObj`).
2. Over any field $K$, preservation of `HasSplitSpectrum` under intertwining linear equivalences,
   binary and finite products, bounded-support direct sums, and Kronecker tensor products
   (`hasSplitSpectrum_kroneckerTensorObj`), multiplicative factorization of Kronecker eigenvalues
   (`exists_mul_hasEigenvalue_of_hasEigenvalue_kroneckerTensorObj`), realization of upper-triangular
   diagonal entries as eigenvalues (`hasEigenvalue_diag_of_upperTriangular`), and automatic split
   spectrum over algebraically closed fields (`hasSplitSpectrum_of_isAlgClosed`).
3. Over any field $K$, equivalence between `IsSemisimple` and spanning of eigenspaces
   (`isSemisimple_iff_iSup_eigenspace_eq_top`), preservation of semisimplicity across surjective
   morphisms, invariant quotients, finite-dimensional invariant subspaces, arbitrary direct sums,
   finite products, and differences of commuting semisimple operators
   (`IsSemisimple.sub_of_commute`).

## Main declarations

- `ModuleWithEndo.isSemisimple_prodObj`, `ModuleWithEndo.isSemisimple_kroneckerTensorObj`:
  preservation of `IsSemisimple` under binary products and Kronecker tensor products over a
  commutative ring.
- `ModuleWithEndo.hasSplitSpectrum_kroneckerTensorObj`,
  `ModuleWithEndo.exists_mul_hasEigenvalue_of_hasEigenvalue_kroneckerTensorObj`,
  `ModuleWithEndo.hasEigenvalue_diag_of_upperTriangular`,
  `ModuleWithEndo.hasSplitSpectrum_of_isAlgClosed`: spectral multiplicativity under Kronecker
  tensor products and upper-triangular split spectrum over fields.
- `ModuleWithEndo.isSemisimple_iff_iSup_eigenspace_eq_top`,
  `ModuleWithEndo.isSemisimple_of_surjective_hom`, `ModuleWithEndo.isSemisimple_quotientObj`,
  `ModuleWithEndo.isSemisimple_restrictToInvariantSubmodule`,
  `ModuleWithEndo.isSemisimple_directSumObj`, `ModuleWithEndo.isSemisimple_piObj`,
  `ModuleWithEndo.IsSemisimple.hasSplitSpectrum`, `ModuleWithEndo.IsSemisimple.sub_of_commute`:
  eigenspace-span characterization and inheritance of semisimplicity over fields.
-/

public section

namespace PaperLib

section CommRingSemisimplicity

universe u

open TensorProduct CategoryTheory

namespace ModuleWithEndo

variable {R : Type u} [CommRing R]

/-- Any endomorphism of a subsingleton $R$-module is semisimple via the empty basis. -/
lemma isSemisimple_of_subsingleton {M : Type u} [AddCommGroup M] [Module R M] [Subsingleton M]
    (f : M →ₗ[R] M) :
    IsSemisimple f :=
  ⟨PEmpty.{u + 1}, Module.Basis.empty M, fun i ↦ PEmpty.elim i, fun i ↦ PEmpty.elim i⟩

/-- Any scalar multiple $c \cdot \mathrm{id}_M$ on a free $R$-module $M$ is semisimple. -/
lemma isSemisimple_smul_id_of_free {M : Type u} [AddCommGroup M] [Module R M] [Module.Free R M]
    (c : R) :
    IsSemisimple (c • (LinearMap.id : M →ₗ[R] M)) :=
  ⟨ULift.{u} (Module.Free.ChooseBasisIndex R M),
    (Module.Free.chooseBasis R M).reindex Equiv.ulift.symm, fun _ ↦ c, fun _ ↦ by simp⟩

/-- The identity endomorphism on any free $R$-module is semisimple. -/
lemma isSemisimple_id_of_free {M : Type u} [AddCommGroup M] [Module R M] [Module.Free R M] :
    IsSemisimple (LinearMap.id : M →ₗ[R] M) := by
  simpa using isSemisimple_smul_id_of_free (R := R) (M := M) 1

/-- Binary direct sums in `ModuleWithEndo R` preserve `IsSemisimple`. -/
lemma isSemisimple_prodObj {X Y : ModuleWithEndo.{u} R}
    (hX : IsSemisimple X.endo) (hY : IsSemisimple Y.endo) :
    IsSemisimple (X.prodObj Y).endo := by
  rcases hX with ⟨ι₁, b₁, μ₁, hb₁⟩
  rcases hY with ⟨ι₂, b₂, μ₂, hb₂⟩
  refine ⟨ι₁ ⊕ ι₂, b₁.prod b₂, Sum.elim μ₁ μ₂, ?_⟩
  rintro (i₁ | i₂) <;> simp [Module.Basis.prod_apply, hb₁, hb₂]

/-- Multiplicative Kronecker tensor products in `ModuleWithEndo R` preserve `IsSemisimple`. -/
theorem isSemisimple_kroneckerTensorObj {X Y : ModuleWithEndo.{u} R}
    (hX : IsSemisimple X.endo) (hY : IsSemisimple Y.endo) :
    IsSemisimple (X.kroneckerTensorObj Y).endo := by
  rcases hX with ⟨ι₁, b₁, μ₁, hb₁⟩
  rcases hY with ⟨ι₂, b₂, μ₂, hb₂⟩
  refine ⟨ι₁ × ι₂, b₁.tensorProduct b₂, fun p ↦ μ₁ p.1 * μ₂ p.2, fun ⟨i₁, i₂⟩ ↦ ?_⟩
  simp only [Module.Basis.tensorProduct_apply, TensorProduct.map_tmul,
    hb₁ i₁, hb₂ i₂, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm]

end ModuleWithEndo

end CommRingSemisimplicity

section KroneckerSplitSpectrum

universe u

open TensorProduct CategoryTheory

namespace ModuleWithEndo

variable {K : Type u} [Field K]

/-- Every object with split spectrum over a field $K$ is finite-dimensional over $K$. -/
lemma HasSplitSpectrum.finite {U : ModuleWithEndo.{u} K} (hU : HasSplitSpectrum U) :
    Module.Finite K U.M := by
  rcases hU with ⟨ι, _, _, b, _, _, _, _⟩
  exact Module.Finite.of_basis b

/-- Over a field $K$, if $\mu_1$ is an eigenvalue of $U.\mathrm{endo}$ and $\mu_2$ is an
eigenvalue of $W.\mathrm{endo}$, then $\mu_1 \mu_2$ is an eigenvalue of
`(U.kroneckerTensorObj W).endo`. -/
lemma hasEigenvalue_kroneckerTensorObj_of_hasEigenvalue
    {U W : ModuleWithEndo.{u} K} {μ₁ μ₂ : K}
    (h₁ : HasEigenvalue U.endo μ₁) (h₂ : HasEigenvalue W.endo μ₂) :
    HasEigenvalue (U.kroneckerTensorObj W).endo (μ₁ * μ₂) := by
  rcases h₁ with ⟨v₁, hv₁, hfv₁⟩
  rcases h₂ with ⟨v₂, hv₂, hfv₂⟩
  refine ⟨v₁ ⊗ₜ[K] v₂, TauCeti.tmul_ne_zero hv₁ hv₂, ?_⟩
  rw [kroneckerTensorObj_endo_tmul, hfv₁, hfv₂, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_smul]

/-- Matrix coefficients of `(U.kroneckerTensorObj W).endo` in the lexicographically reindexed
tensor-product basis `(b₁.tensorProduct b₂).reindex ofLex.symm`. -/
lemma kronecker_reindex_ofLex_repr_endo
    {U W : ModuleWithEndo.{u} K} {ι₁ ι₂ : Type u}
    (b₁ : Module.Basis ι₁ K U.M) (b₂ : Module.Basis ι₂ K W.M) (j i : Lex (ι₁ × ι₂)) :
    ((b₁.tensorProduct b₂).reindex ofLex.symm).repr
      ((U.kroneckerTensorObj W).endo (((b₁.tensorProduct b₂).reindex ofLex.symm) j)) i =
      b₂.repr (W.endo (b₂ (ofLex j).2)) (ofLex i).2 *
        b₁.repr (U.endo (b₁ (ofLex j).1)) (ofLex i).1 := by
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := toLex.surjective j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := toLex.surjective i
  simp

/-- Upper-triangularity of `(U.kroneckerTensorObj W).endo` in the lexicographically ordered
tensor-product basis when `U.endo` and `W.endo` are upper-triangular in `b₁` and `b₂`. -/
lemma kronecker_reindex_ofLex_upperTriangular
    {U W : ModuleWithEndo.{u} K} {ι₁ ι₂ : Type u} [LinearOrder ι₁] [LinearOrder ι₂]
    (b₁ : Module.Basis ι₁ K U.M) (b₂ : Module.Basis ι₂ K W.M)
    (hU_up : ∀ j₁ i₁ : ι₁, j₁ < i₁ → b₁.repr (U.endo (b₁ j₁)) i₁ = 0)
    (hW_up : ∀ j₂ i₂ : ι₂, j₂ < i₂ → b₂.repr (W.endo (b₂ j₂)) i₂ = 0)
    {j i : Lex (ι₁ × ι₂)} (hji : j < i) :
    ((b₁.tensorProduct b₂).reindex ofLex.symm).repr
      ((U.kroneckerTensorObj W).endo (((b₁.tensorProduct b₂).reindex ofLex.symm) j)) i = 0 := by
  rw [kronecker_reindex_ofLex_repr_endo]
  rcases Prod.Lex.lt_iff.mp hji with h1 | ⟨_, h2⟩
  · simp [hU_up _ _ h1]
  · simp [hW_up _ _ h2]

/-- Diagonal entries of `(U.kroneckerTensorObj W).endo` in the lexicographically reindexed
tensor-product basis equal pairwise products of the diagonal entries of `U.endo` and `W.endo`. -/
lemma kronecker_reindex_ofLex_diag
    {U W : ModuleWithEndo.{u} K} {ι₁ ι₂ : Type u}
    (b₁ : Module.Basis ι₁ K U.M) (b₂ : Module.Basis ι₂ K W.M)
    (diag₁ : ι₁ → K) (diag₂ : ι₂ → K)
    (hU_diag : ∀ j₁ : ι₁, b₁.repr (U.endo (b₁ j₁)) j₁ = diag₁ j₁)
    (hW_diag : ∀ j₂ : ι₂, b₂.repr (W.endo (b₂ j₂)) j₂ = diag₂ j₂) (j : Lex (ι₁ × ι₂)) :
    ((b₁.tensorProduct b₂).reindex ofLex.symm).repr
      ((U.kroneckerTensorObj W).endo (((b₁.tensorProduct b₂).reindex ofLex.symm) j)) j =
      diag₁ (ofLex j).1 * diag₂ (ofLex j).2 := by
  rw [kronecker_reindex_ofLex_repr_endo, hU_diag, hW_diag, mul_comm]

/-- Multiplicative Kronecker tensor product preserves `HasSplitSpectrum` over any field $K$. -/
theorem hasSplitSpectrum_kroneckerTensorObj
    {U W : ModuleWithEndo.{u} K} (hU : HasSplitSpectrum U) (hW : HasSplitSpectrum W) :
    HasSplitSpectrum (U.kroneckerTensorObj W) := by
  rcases hU with ⟨ι₁, hfin₁, hord₁, b₁, diag₁, hU_up, hU_diag, hU_eig⟩
  rcases hW with ⟨ι₂, hfin₂, hord₂, b₂, diag₂, hW_up, hW_diag, hW_eig⟩
  refine ⟨Lex (ι₁ × ι₂), Fintype.ofEquiv (ι₁ × ι₂) toLex, inferInstance,
    (b₁.tensorProduct b₂).reindex ofLex.symm, fun p ↦ diag₁ (ofLex p).1 * diag₂ (ofLex p).2,
    fun j i hji ↦ kronecker_reindex_ofLex_upperTriangular b₁ b₂ hU_up hW_up hji,
    fun j ↦ kronecker_reindex_ofLex_diag b₁ b₂ diag₁ diag₂ hU_diag hW_diag j,
    fun i ↦ hasEigenvalue_kroneckerTensorObj_of_hasEigenvalue
      (hU_eig (ofLex i).1) (hW_eig (ofLex i).2)⟩

/-- Every eigenvalue of `(U.kroneckerTensorObj W).endo` for split-spectrum objects $U, W$ factors
as a product $\mu_1 \mu_2$ of eigenvalues of $U.\mathrm{endo}$ and $W.\mathrm{endo}$. -/
theorem exists_mul_hasEigenvalue_of_hasEigenvalue_kroneckerTensorObj
    {U W : ModuleWithEndo.{u} K} (hU : HasSplitSpectrum U) (hW : HasSplitSpectrum W)
    {μ : K} (hμ : HasEigenvalue (U.kroneckerTensorObj W).endo μ) :
    ∃ μ₁ μ₂ : K, HasEigenvalue U.endo μ₁ ∧ HasEigenvalue W.endo μ₂ ∧ μ = μ₁ * μ₂ := by
  rcases hU with ⟨ι₁, hfin₁, hord₁, b₁, diag₁, hU_up, hU_diag, hU_eig⟩
  rcases hW with ⟨ι₂, hfin₂, hord₂, b₂, diag₂, hW_up, hW_diag, hW_eig⟩
  let : Fintype (Lex (ι₁ × ι₂)) := Fintype.ofEquiv (ι₁ × ι₂) toLex
  obtain ⟨p, hp⟩ := hasEigenvalue_imp_eq_diag_of_hasSplitSpectrum
    ((b₁.tensorProduct b₂).reindex ofLex.symm)
    (fun p ↦ diag₁ (ofLex p).1 * diag₂ (ofLex p).2)
    (fun j i hji ↦ kronecker_reindex_ofLex_upperTriangular b₁ b₂ hU_up hW_up hji)
    (fun j ↦ kronecker_reindex_ofLex_diag b₁ b₂ diag₁ diag₂ hU_diag hW_diag j) hμ
  exact ⟨diag₁ (ofLex p).1, diag₂ (ofLex p).2, hU_eig (ofLex p).1, hW_eig (ofLex p).2, hp⟩

/-- Every diagonal entry of an endomorphism that is upper-triangular in a finite linearly ordered
basis over a field $K$ is realized as an eigenvalue of that endomorphism. -/
lemma hasEigenvalue_diag_of_upperTriangular
    {M : Type u} [AddCommGroup M] [Module K M] {f : M →ₗ[K] M}
    {ι : Type u} [Finite ι] [LinearOrder ι] (b : Module.Basis ι K M) (diag : ι → K)
    (h_up : ∀ j i : ι, j < i → b.repr (f (b j)) i = 0)
    (h_diag : ∀ j : ι, b.repr (f (b j)) j = diag j) (i₀ : ι) :
    HasEigenvalue f (diag i₀) := by
  cases nonempty_fintype ι
  let Sle : Finset ι := Finset.univ.filter (· ≤ i₀)
  let Slt : Finset ι := Finset.univ.filter (· < i₀)
  have hsub : Slt ⊂ Sle := Finset.ssubset_iff_of_subset
    (fun j hj ↦ by
      simp only [Slt, Sle, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact le_of_lt hj) |>.mpr ⟨i₀, by simp [Sle], by simp [Slt]⟩
  let g : M →ₗ[K] M := f - diag i₀ • LinearMap.id
  let L : (Sle → K) →ₗ[K] (Slt → K) :=
    LinearMap.pi fun k : Slt ↦
      FunLike.evalLinearMap K (ι →₀ K) k.val ∘ₗ b.repr.toLinearMap ∘ₗ g ∘ₗ
        (∑ j : Sle, LinearMap.smulRight (LinearMap.proj j) (b j.val))
  have hcard : Module.finrank K (Slt → K) < Module.finrank K (Sle → K) := by
    simp only [Module.finrank_pi, Fintype.card_coe]; simpa using Finset.card_lt_card hsub
  have hnotinj : LinearMap.ker L ≠ ⊥ := LinearMap.ker_eq_bot.not.mpr fun hinj ↦
    not_le_of_gt hcard (LinearMap.finrank_le_finrank_of_injective hinj)
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnotinj
  let v : M := ∑ j : Sle, c j • b j.val
  have hv_ne : v ≠ 0 := fun hv0 ↦ hc_ne <| funext fun j ↦ by
    have hrepr := congr_arg (fun x ↦ b.repr x j.val) hv0
    simp only [v, map_sum, map_smul, Module.Basis.repr_self, sum_apply,
      smul_apply, smul_eq_mul, map_zero, zero_apply] at hrepr
    rw [Finset.sum_eq_single j] at hrepr
    · simpa using hrepr
    · intro j' _ hjj'
      have hne : j'.val ≠ j.val := fun h ↦ hjj' (Subtype.ext h)
      simp [hne]
    · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
  have hgv : g v = 0 := by
    apply b.repr.injective
    rw [map_zero]
    ext k
    simp only [zero_apply]
    rcases lt_trichotomy k i₀ with hlt | rfl | hgt
    · simpa [L, v] using congr_fun hc_mem ⟨k, by simp [Slt, hlt]⟩
    · simp only [v, g, map_sum, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases lt_or_eq_of_le (Finset.mem_filter.mp j.property).2 with hjlt | hjeq
      · simp [map_sub, map_smul, h_up j.val k hjlt, Module.Basis.repr_self, ne_of_lt hjlt]
      · simp [hjeq, map_sub, map_smul, h_diag k, Module.Basis.repr_self]
    · simp only [v, g, map_sum, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hjlt : j.val < k := lt_of_le_of_lt (Finset.mem_filter.mp j.property).2 hgt
      simp [map_sub, map_smul, h_up j.val k hjlt, Module.Basis.repr_self, ne_of_lt hjlt]
  refine ⟨v, hv_ne, sub_eq_zero.mp ?_⟩
  simpa [g] using hgv

/-- Any object of `ModuleWithEndo K` whose underlying space is a subsingleton has split spectrum. -/
lemma hasSplitSpectrum_of_subsingleton (U : ModuleWithEndo.{u} K) [Subsingleton U.M] :
    HasSplitSpectrum U := by
  let eEmpty : PEmpty.{1} ≃ ULift.{u} (Fin 0) :=
    ⟨PEmpty.elim, fun x ↦ Fin.elim0 x.down, fun x ↦ PEmpty.elim x, fun x ↦ Fin.elim0 x.down⟩
  exact ⟨ULift.{u} (Fin 0), inferInstance, inferInstance,
    (Module.Basis.empty U.M).reindex eEmpty, fun x ↦ Fin.elim0 x.down,
    fun j _ _ ↦ Fin.elim0 j.down, fun j ↦ Fin.elim0 j.down, fun i ↦ Fin.elim0 i.down⟩

/-- Over an algebraically closed field $K$, every finite-dimensional object of `ModuleWithEndo K`
has split spectrum. -/
theorem hasSplitSpectrum_of_isAlgClosed [IsAlgClosed K]
    (U : ModuleWithEndo.{u} K) [Module.Finite K U.M] :
    HasSplitSpectrum U := by
  suffices ∀ (n : ℕ) (W : ModuleWithEndo.{u} K) [Module.Finite K W.M],
      Module.finrank K W.M = n → HasSplitSpectrum W from this (Module.finrank K U.M) U rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ hdim
    rcases n with _ | n
    · have : Subsingleton W.M := (Module.finrank_zero_iff (R := K) (M := W.M)).mp hdim
      exact hasSplitSpectrum_of_subsingleton W
    · have : Nontrivial W.M :=
        Module.finrank_pos_iff (R := K) (M := W.M) |>.mp (by rw [hdim]; exact Nat.succ_pos n)
      obtain ⟨μ₀, hμ₀⟩ := Module.End.exists_eigenvalue W.endo
      obtain ⟨v₀, hv₀⟩ := hμ₀.exists_hasEigenvector
      let L : Submodule K W.M := Submodule.span K {v₀}
      have hL : W.IsInvariantSubmodule L := fun x hx ↦ by
        rw [Submodule.mem_span_singleton] at hx ⊢
        rcases hx with ⟨c, rfl⟩
        exact ⟨c * μ₀, by rw [map_smul, hv₀.apply_eq_smul, smul_smul, mul_comm]⟩
      have hdimQ : Module.finrank K (W.quotientObj L hL).M = n := by
        have hsum := Submodule.finrank_quotient_add_finrank L
        have hdimL : Module.finrank K L = 1 := finrank_span_singleton hv₀.2
        change Module.finrank K (W.M ⧸ L) = n
        omega
      rcases ih n (Nat.lt_succ_self n) (W.quotientObj L hL) hdimQ with
        ⟨ιQ, hfinQ, hordQ, bQ, diagQ, hQ_up, hQ_diag, _⟩
      obtain ⟨sec, hsec⟩ := LinearMap.exists_rightInverse_of_surjective L.mkQ L.range_mkQ
      have hsec_app : ∀ q, L.mkQ (sec q) = q := fun q ↦ LinearMap.congr_fun hsec q
      let coeInj : Function.Injective ((↑) : ιQ → WithBot ιQ) := WithBot.coe_injective
      let fvec : WithBot ιQ → W.M
        | ⊥ => v₀
        | (i : ιQ) => sec (bQ i)
      have hli : LinearIndependent K fvec := by
        classical
        rw [linearIndependent_iff']
        intro s g hsum j hj
        have hmkQ : L.mkQ (∑ x ∈ s, g x • fvec x) = 0 := by rw [hsum, map_zero]
        let J : Finset ιQ := s.preimage ((↑) : ιQ → WithBot ιQ) coeInj.injOn
        have hfim : s.filter (fun x : WithBot ιQ ↦ x ≠ ⊥) = J.image ((↑) : ιQ → WithBot ιQ) := by
          ext x; cases x <;> simp [J]
        have hQsum : ∑ i ∈ J, g (i : WithBot ιQ) • bQ i = 0 := by
          have h1 : L.mkQ (∑ x ∈ s, g x • fvec x) = ∑ i ∈ J, g (i : WithBot ιQ) • bQ i := by
            rw [map_sum, ← Finset.sum_filter_add_sum_filter_not s (fun x : WithBot ιQ ↦ x ≠ ⊥)]
            have hnot : ∑ x ∈ s.filter (fun y : WithBot ιQ ↦ ¬ y ≠ ⊥),
                L.mkQ (g x • fvec x) = 0 := Finset.sum_eq_zero fun x hx ↦ by
              cases x with
              | bot =>
                simp [fvec, map_smul, Submodule.mkQ_apply,
                  (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.subset_span rfl)]
              | coe _ => simp at hx
            rw [hnot, add_zero, hfim, Finset.sum_image (fun _ _ _ _ h ↦ coeInj h)]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [fvec, hsec_app]
          exact h1.symm.trans hmkQ
        have hgcoe : ∀ i : ιQ, (i : WithBot ιQ) ∈ s → g (i : WithBot ιQ) = 0 := fun i hi ↦
          linearIndependent_iff'.mp bQ.linearIndependent J (fun k ↦ g (k : WithBot ιQ)) hQsum i
            (Finset.mem_preimage.mpr hi)
        cases j with
        | coe i => exact hgcoe i hj
        | bot =>
          have honly : ∑ x ∈ s, g x • fvec x = g ⊥ • v₀ :=
            Finset.sum_eq_single_of_mem ⊥ hj fun b hb hne ↦ by
              cases b with
              | bot => exact False.elim (hne rfl)
              | coe i => simp [hgcoe i hb]
          exact (smul_eq_zero.mp (honly ▸ hsum)).resolve_right hv₀.2
      have hspan : ⊤ ≤ Submodule.span K (Set.range fvec) := fun x _ ↦ by
        have hdiff : x - sec (L.mkQ x) ∈ L :=
          (Submodule.Quotient.mk_eq_zero L).mp (by
            rw [← Submodule.mkQ_apply, map_sub, hsec_app, sub_self])
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hdiff
        have hsec_mem : sec (L.mkQ x) ∈ Submodule.span K (Set.range fvec) := by
          rw [← bQ.sum_repr (L.mkQ x), map_sum]
          refine Submodule.sum_mem _ fun i _ ↦ ?_
          rw [map_smul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i : WithBot ιQ), rfl⟩)
        have hxeq : x = c • v₀ + sec (L.mkQ x) := by rw [hc]; abel
        rw [hxeq]
        exact Submodule.add_mem _ (Submodule.smul_mem _ c (Submodule.subset_span ⟨⊥, rfl⟩)) hsec_mem
      let bW : Module.Basis (WithBot ιQ) K W.M := Module.Basis.mk hli hspan
      let diagW : WithBot ιQ → K
        | ⊥ => μ₀
        | (i : ιQ) => diagQ i
      have h_sec_repr : ∀ (q : (W.quotientObj L hL).M) (i : ιQ),
          bW.repr (sec q) (i : WithBot ιQ) = bQ.repr q i := fun q i ↦ by
        conv_lhs => rw [← bQ.sum_repr q, map_sum, map_sum]
        rw [sum_apply, Finset.sum_eq_single i]
        · have hbW : sec (bQ i) = bW (i : WithBot ιQ) := by simp [bW, fvec]
          simp [hbW]
        · intro k _ hki
          have hbW : sec (bQ k) = bW (k : WithBot ιQ) := by simp [bW, fvec]
          have hne : (k : WithBot ιQ) ≠ (i : WithBot ιQ) := fun h ↦ hki (coeInj h)
          simp [hbW, Module.Basis.repr_self, hne]
        · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
      have h_endo_coe : ∀ (j i : ιQ),
          bW.repr (W.endo (bW (j : WithBot ιQ))) (i : WithBot ιQ) =
            bQ.repr ((W.quotientObj L hL).endo (bQ j)) i := fun j i ↦ by
        have hbW : bW (j : WithBot ιQ) = sec (bQ j) := by simp [bW, fvec]
        rw [hbW]
        have hker : W.endo (sec (bQ j)) - sec ((W.quotientObj L hL).endo (bQ j)) ∈ L :=
          (Submodule.Quotient.mk_eq_zero L).mp (by
            have h1 : L.mkQ (W.endo (sec (bQ j))) =
                (W.quotientObj L hL).endo (L.mkQ (sec (bQ j))) :=
              (W.quotientObj_endo_mkQ L hL (sec (bQ j))).symm
            rw [← Submodule.mkQ_apply, map_sub, h1, hsec_app, hsec_app, sub_self])
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hker
        have heq : W.endo (sec (bQ j)) = c • bW ⊥ + sec ((W.quotientObj L hL).endo (bQ j)) := by
          have hv : bW ⊥ = v₀ := by simp [bW, fvec]
          rw [hv, hc]; abel
        rw [heq, map_add, map_smul, add_apply, smul_apply, Module.Basis.repr_self]
        simp [h_sec_repr]
      have hW_up : ∀ j i : WithBot ιQ, j < i → bW.repr (W.endo (bW j)) i = 0 := fun j i hji ↦ by
        cases j with
        | bot =>
          cases i with
          | bot => exact False.elim (lt_irrefl _ hji)
          | coe i' =>
            have hbW : bW ⊥ = v₀ := by simp [bW, fvec]
            rw [hbW, hv₀.apply_eq_smul, ← hbW, map_smul, Module.Basis.repr_self]; simp
        | coe j' =>
          cases i with
          | bot => exact False.elim (not_lt_bot hji)
          | coe i' => rw [h_endo_coe j' i']; exact hQ_up j' i' (WithBot.coe_lt_coe.mp hji)
      have hW_diag : ∀ j : WithBot ιQ, bW.repr (W.endo (bW j)) j = diagW j := fun j ↦ by
        cases j with
        | bot =>
          have hbW : bW ⊥ = v₀ := by simp [bW, fvec]
          rw [hbW, hv₀.apply_eq_smul, ← hbW, map_smul, Module.Basis.repr_self]; simp [diagW]
        | coe j' => rw [h_endo_coe j' j']; exact hQ_diag j'
      let : Fintype (WithBot ιQ) := Fintype.ofEquiv (Option ιQ) (Equiv.refl _)
      exact ⟨WithBot ιQ, inferInstance, inferInstance, bW, diagW, hW_up, hW_diag,
        hasEigenvalue_diag_of_upperTriangular bW diagW hW_up hW_diag⟩

/-- Transport `HasSplitSpectrum` along an intertwining $K$-linear equivalence. -/
lemma HasSplitSpectrum.of_linearEquiv {U W : ModuleWithEndo.{u} K}
    (e : U.M ≃ₗ[K] W.M) (hcomm : ∀ x : U.M, e (U.endo x) = W.endo (e x))
    (hU : HasSplitSpectrum U) :
    HasSplitSpectrum W := by
  rcases hU with ⟨ι, hfin, hord, b, diag, h_up, h_diag, h_eig⟩
  have hmap_repr : ∀ (y : U.M) (k : ι), (b.map e).repr (e y) k = b.repr y k := fun y k ↦ by
    conv_lhs => rw [← b.sum_repr y, map_sum, map_sum]
    simp [Module.Basis.repr_self]
  refine ⟨ι, hfin, hord, b.map e, diag, fun j i hji ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · rw [Module.Basis.map_apply, ← hcomm, hmap_repr]; exact h_up j i hji
  · rw [Module.Basis.map_apply, ← hcomm, hmap_repr]; exact h_diag j
  · rcases h_eig i with ⟨v, hv, hfv⟩
    exact ⟨e v, e.map_ne_zero_iff.mpr hv, by rw [← hcomm, hfv, map_smul]⟩

/-- Binary products `prodObj` preserve `HasSplitSpectrum`. -/
lemma hasSplitSpectrum_prodObj {U W : ModuleWithEndo.{u} K}
    (hU : HasSplitSpectrum U) (hW : HasSplitSpectrum W) :
    HasSplitSpectrum (U.prodObj W) := by
  rcases hU with ⟨ι₁, hfin₁, hord₁, b₁, diag₁, hU_up, hU_diag, _⟩
  rcases hW with ⟨ι₂, hfin₂, hord₂, b₂, diag₂, hW_up, hW_diag, _⟩
  let : Fintype (ι₁ ⊕ₗ ι₂) := Fintype.ofEquiv (ι₁ ⊕ ι₂) toLex
  let b : Module.Basis (ι₁ ⊕ₗ ι₂) K (U.prodObj W).M := (b₁.prod b₂).reindex ofLex.symm
  let diag : (ι₁ ⊕ₗ ι₂) → K := fun s ↦ Sum.elim diag₁ diag₂ (ofLex s)
  have hbrepr : ∀ (x : (U.prodObj W).M) (s : ι₁ ⊕ₗ ι₂),
      b.repr x s = (b₁.prod b₂).repr x (ofLex s) := fun x s ↦ by simp [b]
  have hbapp : ∀ s : ι₁ ⊕ₗ ι₂, b s = (b₁.prod b₂) (ofLex s) := fun s ↦ by simp [b]
  have h_up : ∀ j i : ι₁ ⊕ₗ ι₂, j < i → b.repr ((U.prodObj W).endo (b j)) i = 0 := by
    intro j i hji
    obtain ⟨j₀, rfl⟩ := toLex.surjective j
    obtain ⟨i₀, rfl⟩ := toLex.surjective i
    rw [hbrepr, hbapp, ofLex_toLex, ofLex_toLex]
    have hlex : Sum.Lex (· < ·) (· < ·) j₀ i₀ := hji
    cases hlex with
    | inl h => simpa [Module.Basis.prod_apply] using hU_up _ _ h
    | inr h => simpa [Module.Basis.prod_apply] using hW_up _ _ h
    | sep a b' => simp [Module.Basis.prod_apply]
  have h_diag : ∀ j : ι₁ ⊕ₗ ι₂, b.repr ((U.prodObj W).endo (b j)) j = diag j := by
    intro j
    obtain ⟨j₀ | j₀, rfl⟩ := toLex.surjective j
    · rw [hbrepr, hbapp, ofLex_toLex]
      simpa [diag, Module.Basis.prod_apply] using hU_diag j₀
    · rw [hbrepr, hbapp, ofLex_toLex]
      simpa [diag, Module.Basis.prod_apply] using hW_diag j₀
  exact ⟨ι₁ ⊕ₗ ι₂, inferInstance, inferInstance, b, diag, h_up, h_diag,
    hasEigenvalue_diag_of_upperTriangular b diag h_up h_diag⟩

/-- Finite products `piObj` preserve `HasSplitSpectrum`. -/
lemma hasSplitSpectrum_piObj {ι : Type u} [Finite ι] (X : ι → ModuleWithEndo.{u} K)
    (hX : ∀ i : ι, HasSplitSpectrum (X i)) :
    HasSplitSpectrum (piObj X) := by
  classical
  cases nonempty_fintype ι
  let W : Finset ι → Submodule K (∀ i : ι, (X i).M) := fun S ↦
    { carrier := {v | ∀ i ∉ S, v i = 0}
      add_mem' := fun ha hb i hi ↦ by simp [ha i hi, hb i hi]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c _ ha i hi ↦ by simp [ha i hi] }
  have hW_inv : ∀ S : Finset ι, (piObj X).IsInvariantSubmodule (W S) := fun S v hv i hi ↦ by
    rw [piObj_endo_apply, hv i hi, map_zero]
  have hS : ∀ S : Finset ι,
      HasSplitSpectrum ((piObj X).restrictToInvariantSubmodule (W S) (hW_inv S)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have : Subsingleton ↥(W ∅) := ⟨fun x y ↦ Subtype.ext (funext fun i ↦
        (x.property i (Finset.notMem_empty i)).trans (y.property i (Finset.notMem_empty i)).symm)⟩
      exact hasSplitSpectrum_of_subsingleton _
    | insert a s ha ih =>
      let Z := (piObj X).restrictToInvariantSubmodule (W s) (hW_inv s)
      let e : ((X a).M × ↥(W s)) ≃ₗ[K] ↥(W (insert a s)) :=
        { toFun := fun p ↦ ⟨Pi.single a p.1 + p.2.val, fun i hi ↦ by
            have hia : i ≠ a := fun h ↦ hi (h ▸ Finset.mem_insert_self a s)
            have his : i ∉ s := fun h ↦ hi (Finset.mem_insert_of_mem h)
            simp [Pi.single_eq_of_ne hia, p.2.property i his]⟩
          map_add' := fun p q ↦ Subtype.ext (funext fun i ↦ by
            by_cases hia : i = a
            · subst hia; simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply,
                Pi.single_eq_same]; abel
            · simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply,
                Pi.single_eq_of_ne hia]; abel)
          map_smul' := fun c p ↦ Subtype.ext (funext fun i ↦ by simp [Pi.single_smul])
          invFun := fun z ↦ (z.val a, ⟨z.val - Pi.single a (z.val a), fun i hi ↦ by
            by_cases hia : i = a
            · rw [hia]; simp
            · have hins : i ∉ insert a s := fun h ↦ (Finset.mem_insert.mp h).elim hia hi
              simp [Pi.single_eq_of_ne hia, z.property i hins]⟩)
          left_inv := fun p ↦ Prod.ext (by simp [p.2.property a ha]) (Subtype.ext (funext fun i ↦ by
            by_cases hia : i = a
            · rw [hia]; simp [p.2.property a ha]
            · simp [Pi.single_eq_of_ne hia]))
          right_inv := fun z ↦ Subtype.ext (funext fun i ↦ by simp) }
      refine (hasSplitSpectrum_prodObj (hX a) ih).of_linearEquiv e
        fun p ↦ Subtype.ext (funext fun i ↦ ?_)
      change Pi.single (M := fun j ↦ (X j).M) a ((X a).endo p.1) i + (X i).endo (p.2.val i) =
        (X i).endo (Pi.single (M := fun j ↦ (X j).M) a p.1 i + p.2.val i)
      by_cases hia : i = a
      · subst hia; simp
      · simp [Pi.single_eq_of_ne hia]
  let eTop : ↥(W Finset.univ) ≃ₗ[K] (piObj X).M :=
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun v ↦ ⟨v, fun i hi ↦ False.elim (hi (Finset.mem_univ i))⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact (hS Finset.univ).of_linearEquiv eTop fun _ ↦ rfl

/-- Direct sums with finitely many nontrivial summands preserve `HasSplitSpectrum`. -/
lemma hasSplitSpectrum_directSumObj_of_bddSupport {ι : Type u} [DecidableEq ι]
    (X : ι → ModuleWithEndo.{u} K) (hfin : Set.Finite {i : ι | Nontrivial (X i).M})
    (hX : ∀ i : ι, HasSplitSpectrum (X i)) :
    HasSplitSpectrum (directSumObj X) := by
  refine (hasSplitSpectrum_piObj (fun s : hfin.toFinset ↦ X s.val) fun s ↦ hX s.val).of_linearEquiv
    (directSumLinearEquivFinitePi X hfin).symm fun v ↦ ?_
  apply (directSumLinearEquivFinitePi X hfin).injective
  rw [(directSumLinearEquivFinitePi X hfin).apply_symm_apply]
  ext s
  have h1 : (directSumLinearEquivFinitePi X hfin)
      ((directSumObj X).endo ((directSumLinearEquivFinitePi X hfin).symm v)) s =
      (X s.val).endo (((directSumLinearEquivFinitePi X hfin).symm v) s.val) :=
    directSumObj_endo_apply X ((directSumLinearEquivFinitePi X hfin).symm v) s.val
  have h2 : ((directSumLinearEquivFinitePi X hfin).symm v) s.val = v s :=
    congr_fun ((directSumLinearEquivFinitePi X hfin).apply_symm_apply v) s
  rw [h1, h2, piObj_endo_apply]

/-- An eigenvalue of `directSumObj X` over a field $K$ occurs if and only if it occurs on some
summand `X i`. -/
lemma hasEigenvalue_directSumObj_iff {ι : Type u} [DecidableEq ι]
    (X : ι → ModuleWithEndo.{u} K) (μ : K) :
    HasEigenvalue (directSumObj X).endo μ ↔ ∃ i : ι, HasEigenvalue (X i).endo μ := by
  refine ⟨fun ⟨m, hm_ne, hfm⟩ ↦ ?_, fun ⟨i, v, hv_ne, hfv⟩ ↦ ?_⟩
  · have hex : ∃ i : ι, m i ≠ 0 := by
      by_contra hall
      exact hm_ne (DirectSum.ext_component K fun i ↦ not_ne_iff.mp fun hi ↦ hall ⟨i, hi⟩)
    rcases hex with ⟨i, hmi⟩
    have h1 := congr_arg (fun z : (directSumObj X).M ↦ z i) hfm
    rw [directSumObj_endo_apply, DirectSum.smul_apply] at h1
    exact ⟨i, m i, hmi, h1⟩
  · refine ⟨DirectSum.lof K ι (fun j ↦ (X j).M) i v,
      fun h0 ↦ hv_ne (by simpa using congr_arg (· i) h0), ?_⟩
    rw [directSumObj_endo_lof, hfv, map_smul]

end ModuleWithEndo

end KroneckerSplitSpectrum

section FieldSemisimplicityInheritance

universe u

open TensorProduct CategoryTheory

namespace ModuleWithEndo

variable {K : Type u} [Field K]

/-- Over a field $K$, an endomorphism $f : M \toₗ[K] M$ satisfies `IsSemisimple` (admits an
eigenvector basis) if and only if its eigenspaces span $M$. -/
theorem isSemisimple_iff_iSup_eigenspace_eq_top
    {M : Type u} [AddCommGroup M] [Module K M] (f : M →ₗ[K] M) :
    IsSemisimple f ↔ (⨆ μ : K, Module.End.eigenspace f μ) = ⊤ := by
  refine ⟨IsSemisimple.iSup_eigenspace_eq_top, fun htop ↦ ?_⟩
  classical
  let I : K → Type u := fun μ ↦ Module.Basis.ofVectorSpaceIndex K (Module.End.eigenspace f μ)
  let bμ : ∀ μ : K, Module.Basis (I μ) K (Module.End.eigenspace f μ) :=
    fun μ ↦ Module.Basis.ofVectorSpace K (Module.End.eigenspace f μ)
  let v : (Σ μ : K, I μ) → M := fun p ↦ (bμ p.1 p.2 : M)
  have hli : LinearIndependent K v := by
    rw [linearIndependent_iff']
    intro s c hsum p₀ hp₀
    let Sμ : Finset K := s.image Sigma.fst
    let g : K → M := fun μ ↦ ∑ p ∈ s.filter (fun q ↦ q.1 = μ), c p • v p
    have hg_mem : ∀ μ : K, g μ ∈ Module.End.eigenspace f μ := fun μ ↦
      Submodule.sum_mem _ fun p hp ↦ by
        rw [← (Finset.mem_filter.mp hp).2]
        exact Submodule.smul_mem _ _ (bμ p.1 p.2).property
    have hg_sum : ∑ μ ∈ Sμ, g μ = 0 :=
      (Finset.sum_fiberwise_of_maps_to
        (fun _ hx ↦ Finset.mem_image_of_mem Sigma.fst hx) (fun p ↦ c p • v p)).trans hsum
    have hg_zero : g p₀.1 = 0 := by
      have hindep := (Module.End.eigenspaces_iSupIndep f).supIndep' Sμ
      have hp₀S : p₀.1 ∈ Sμ := Finset.mem_image_of_mem _ hp₀
      have hdisj := Finset.supIndep_iff_disjoint_erase.mp hindep p₀.1 hp₀S
      have hneg : g p₀.1 = - ∑ μ ∈ Sμ.erase p₀.1, g μ :=
        eq_neg_of_add_eq_zero_left ((Finset.add_sum_erase Sμ g hp₀S).trans hg_sum)
      refine Disjoint.le_bot hdisj ⟨hg_mem p₀.1, ?_⟩
      rw [hneg]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun μ hμ ↦
        Finset.le_sup (f := Module.End.eigenspace f) hμ (hg_mem μ))
    rcases p₀ with ⟨μ₀, j₀⟩
    let J : Finset (I μ₀) := s.preimage (Sigma.mk μ₀) sigma_mk_injective.injOn
    have hfim : s.filter (fun q ↦ q.1 = μ₀) = J.image (Sigma.mk μ₀) := by
      ext ⟨μ', j'⟩
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_preimage, J]
      exact ⟨fun ⟨hmem, h⟩ ↦ h ▸ ⟨j', hmem, rfl⟩,
        fun ⟨k, hk, heq⟩ ↦ by cases heq; exact ⟨hk, rfl⟩⟩
    have hJsum : ∑ j ∈ J, c ⟨μ₀, j⟩ • bμ μ₀ j = 0 := by
      apply Subtype.ext; push_cast
      have h1 : ∑ j ∈ J, c ⟨μ₀, j⟩ • (bμ μ₀ j : M) = g μ₀ := by
        dsimp [g]; rw [hfim, Finset.sum_image (fun _ _ _ _ h ↦ sigma_mk_injective h)]
      exact h1.trans hg_zero
    exact linearIndependent_iff'.mp (bμ μ₀).linearIndependent J
      (fun j ↦ c ⟨μ₀, j⟩) hJsum j₀ (Finset.mem_preimage.mpr hp₀)
  have hspan : ⊤ ≤ Submodule.span K (Set.range v) := by
    rw [← htop]
    refine iSup_le fun μ ↦ ?_
    have hsub : Module.End.eigenspace f μ =
        Submodule.map (Module.End.eigenspace f μ).subtype (⊤ : Submodule K _) := by simp
    rw [hsub, ← (bμ μ).span_eq, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨⟨μ, j⟩, rfl⟩
  refine ⟨Σ μ : K, I μ, Module.Basis.mk hli hspan, Sigma.fst, fun p ↦ ?_⟩
  simp only [Module.Basis.mk_apply, v]
  exact Module.End.mem_eigenspace_iff.mp (bμ p.1 p.2).property

/-- Surjective morphisms in `ModuleWithEndo K` over a field $K$ preserve `IsSemisimple`. -/
theorem isSemisimple_of_surjective_hom {X Y : ModuleWithEndo.{u} K}
    (g : X ⟶ Y) (hg : Function.Surjective g.hom) (hX : IsSemisimple X.endo) :
    IsSemisimple Y.endo := by
  rw [isSemisimple_iff_iSup_eigenspace_eq_top] at hX ⊢
  rw [eq_top_iff]
  have htop : (⊤ : Submodule K Y.M) = Submodule.map g.hom ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top.mpr hg]
  rw [htop, ← hX, Submodule.map_iSup]
  refine iSup_mono fun μ ↦ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact Module.End.mem_eigenspace_iff.mpr
    (by rw [← g.comm_apply x, Module.End.mem_eigenspace_iff.mp hx, map_smul])

/-- Quotient objects by invariant submodules over a field $K$ inherit `IsSemisimple`. -/
theorem isSemisimple_quotientObj (X : ModuleWithEndo.{u} K) (N : Submodule K X.M)
    (hN : X.IsInvariantSubmodule N) (hX : IsSemisimple X.endo) :
    IsSemisimple (X.quotientObj N hN).endo :=
  isSemisimple_of_surjective_hom (X.mkQHom N hN) (X.mkQHom_hom_surjective N hN) hX

/-- Finite-dimensional invariant submodules over a field $K$ inherit `IsSemisimple`. -/
theorem isSemisimple_restrictToInvariantSubmodule (X : ModuleWithEndo.{u} K)
    [Module.Finite K X.M] (N : Submodule K X.M) (hN : X.IsInvariantSubmodule N)
    (hX : IsSemisimple X.endo) :
    IsSemisimple (X.restrictToInvariantSubmodule N hN).endo := by
  rw [isSemisimple_iff_iSup_eigenspace_eq_top] at hX ⊢
  exact Module.End.genEigenspace_restrict_eq_top hN hX

/-- Arbitrary direct sums `directSumObj` over a field $K$ preserve `IsSemisimple`. -/
theorem isSemisimple_directSumObj {ι : Type u} [DecidableEq ι]
    (X : ι → ModuleWithEndo.{u} K) (hX : ∀ i : ι, IsSemisimple (X i).endo) :
    IsSemisimple (directSumObj X).endo := by
  rw [isSemisimple_iff_iSup_eigenspace_eq_top, eq_top_iff]
  suffices ∀ m : (directSumObj X).M,
      m ∈ ⨆ μ : K, Module.End.eigenspace (directSumObj X).endo μ from fun m _ ↦ this m
  intro m
  induction m using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | of i x =>
    rw [← DirectSum.lof_eq_of K]
    have hx_top : x ∈ ⨆ μ : K, Module.End.eigenspace (X i).endo μ := by
      rw [(isSemisimple_iff_iSup_eigenspace_eq_top (X i).endo).mp (hX i)]; trivial
    refine Submodule.iSup_induction _ (motive := fun y ↦
        DirectSum.lof K ι (fun j ↦ (X j).M) i y ∈
          ⨆ μ : K, Module.End.eigenspace (directSumObj X).endo μ) hx_top ?_
      (by simp) (fun _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    intro μ y hy
    refine Submodule.mem_iSup_of_mem μ (Module.End.mem_eigenspace_iff.mpr ?_)
    rw [directSumObj_endo_lof, Module.End.mem_eigenspace_iff.mp hy, map_smul]
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy

/-- Finite products `piObj` over a field $K$ preserve `IsSemisimple`. -/
theorem isSemisimple_piObj {ι : Type u} [Finite ι]
    (X : ι → ModuleWithEndo.{u} K) (hX : ∀ i : ι, IsSemisimple (X i).endo) :
    IsSemisimple (piObj X).endo := by
  classical
  cases nonempty_fintype ι
  let e : (directSumObj X).M ≃ₗ[K] (piObj X).M :=
    DirectSum.linearEquivFunOnFintype K ι fun i ↦ (X i).M
  exact (isSemisimple_iff_of_linearEquiv e fun m ↦ funext fun j ↦
    directSumObj_endo_apply X m j).mp (isSemisimple_directSumObj X hX)

/-- Every finite-dimensional `IsSemisimple` object over a field $K$ satisfies `HasSplitSpectrum`. -/
lemma IsSemisimple.hasSplitSpectrum {U : ModuleWithEndo.{u} K} [Module.Finite K U.M]
    (hU : IsSemisimple U.endo) :
    HasSplitSpectrum U := by
  rcases hU with ⟨ι, b, μ, hb⟩
  have : Finite ι := Module.Finite.finite_basis b
  cases nonempty_fintype ι
  let e := Fintype.equivFin ι
  let b' : Module.Basis (ULift.{u} (Fin (Fintype.card ι))) K U.M :=
    b.reindex (e.trans Equiv.ulift.symm)
  let diag : ULift.{u} (Fin (Fintype.card ι)) → K := fun k ↦ μ (e.symm k.down)
  have h_endo : ∀ j : ULift.{u} (Fin (Fintype.card ι)), U.endo (b' j) = diag j • b' j := fun j ↦ by
    have hb_eq : b' j = b (e.symm j.down) := by simp [b']
    rw [hb_eq, hb]
  have h_up : ∀ j i : ULift.{u} (Fin (Fintype.card ι)),
      j < i → b'.repr (U.endo (b' j)) i = 0 := fun j i hji ↦ by
    rw [h_endo j, map_smul, smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp [ne_of_gt hji]
  have h_diag : ∀ j : ULift.{u} (Fin (Fintype.card ι)),
      b'.repr (U.endo (b' j)) j = diag j := fun j ↦ by
    rw [h_endo j, map_smul, smul_apply, Module.Basis.repr_self]; simp
  exact ⟨ULift.{u} (Fin (Fintype.card ι)), inferInstance, inferInstance, b', diag, h_up, h_diag,
    hasEigenvalue_diag_of_upperTriangular b' diag h_up h_diag⟩

/-- Over a field $K$, two commuting `IsSemisimple` endomorphisms on a finite-dimensional vector
space have `IsSemisimple` difference. -/
theorem IsSemisimple.sub_of_commute {M : Type u} [AddCommGroup M] [Module K M]
    [Module.Finite K M] {f g : M →ₗ[K] M} (hcomm : Commute f g)
    (hf : IsSemisimple f) (hg : IsSemisimple g) :
    IsSemisimple (f - g) := by
  rw [isSemisimple_iff_iSup_eigenspace_eq_top] at hf ⊢
  rw [eq_top_iff, ← hf]
  refine iSup_le fun c₁ ↦ ?_
  let E := Module.End.eigenspace f c₁
  have hEg : ∀ x ∈ E, g x ∈ E := fun x hx ↦ by
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have hc : f (g x) = g (f x) := LinearMap.congr_fun hcomm.eq x
    rw [hc, hx, map_smul]
  let Xg : ModuleWithEndo.{u} K := { M := M, endo := g }
  have hgE_top := (isSemisimple_iff_iSup_eigenspace_eq_top _).mp
    (isSemisimple_restrictToInvariantSubmodule Xg E hEg hg)
  intro x hx
  have hx_top : (⟨x, hx⟩ : E) ∈ ⨆ μ : K,
      Module.End.eigenspace (Xg.restrictToInvariantSubmodule E hEg).endo μ := by
    rw [hgE_top]; trivial
  refine Submodule.iSup_induction _ (motive := fun y : E ↦ (y : M) ∈
      ⨆ μ : K, Module.End.eigenspace (f - g) μ) hx_top ?_ (Submodule.zero_mem _)
    (fun _ _ ha hb ↦ by push_cast; exact Submodule.add_mem _ ha hb)
  intro c₂ y hy
  refine Submodule.mem_iSup_of_mem (c₁ - c₂) (Module.End.mem_eigenspace_iff.mpr ?_)
  have hy_val : g (y : M) = c₂ • (y : M) :=
    congr_arg Subtype.val (Module.End.mem_eigenspace_iff.mp hy)
  rw [LinearMap.sub_apply, Module.End.mem_eigenspace_iff.mp y.property, hy_val, ← sub_smul]

end ModuleWithEndo

end FieldSemisimplicityInheritance

end PaperLib
