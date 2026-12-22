module

public import PaperLib.Algebra.Homology.EmbeddedHomology
public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# GLMY Elementary and Regular Path Complexes and Path Homology of Digraphs

This module develops the homological foundations of path complexes and GLMY path homology of
directed graphs (`Digraph V`, permitting self-loops unless excluded explicitly) over an arbitrary
associative unital ring `R`, following A. Grigor'yan, Y. Lin, Y. Muranov, and S.-T. Yau,
"Homotopy theory for digraphs", *Pure and Applied Mathematics Quarterly* 10(4) (2014), 619–674,
and "Path complexes and their homologies", *Journal of Mathematical Sciences* 248(5) (2020),
564–599, together with S. Bressan, J. Li, S. Ren, and J. Wu, "The embedded homology of
hypergraphs and applications", *Asian Journal of Mathematics* 23(3) (2019), 479–500.

## Main declarations

- `Digraph.ElemPath`, `Digraph.elemPathFace`, `Digraph.elemPathRev`, `Digraph.IsRegularElemPath`,
  `Digraph.RegularElemPath`, `Digraph.IsAllowedRegularPath`
- `Digraph.elemPathBoundary`, `Digraph.elemPathChainComplex`, `Digraph.elemPathChainMap`,
  `Digraph.nonRegularPathSubmodule`, `Digraph.isSubchain_nonRegularPathSubmodule`
- `Digraph.elemToRegularProj`, `Digraph.regularToElemIncl`, `Digraph.regularPathBoundary`,
  `Digraph.regularPathChainComplex`, `Digraph.elemToRegularChainMap`,
  `Digraph.elemQuotNonRegularLinearEquiv`, `Digraph.regularPathChainMap`
- `Digraph.pathRevSign`, `Digraph.elemPathRevChainMap`, `Digraph.regularPathRevChainMap`,
  `Digraph.elemPathRevAction`, `Digraph.regularPathRevAction`,
  `Digraph.unsignedRegularPathRev_anticommutes_and_ne`
- `Digraph.regularPathSubmoduleOfSet`, `Digraph.regularPathSubmoduleLinearEquiv`,
  `Digraph.map_regularPathSubmoduleOfSet_le`, `Digraph.injOn_regularPathChainMap_of_injOn`,
  `Digraph.map_regularPathRevAction_le`, `Digraph.allowedRegularPathSubmodule`,
  `Digraph.omegaChainComplex`, `Digraph.PathHomology`, `Digraph.omegaChainMap`,
  `Digraph.pathHomologyMap`, `Digraph.omegaRevAction`, `Digraph.pathHomologyRevAction`
-/

@[expose] public section

open CategoryTheory

namespace Digraph

universe u v

/-! ### 1. Elementary Paths, Faces, Regularity, and Reversal -/

section ElemPaths

/-- An elementary `n`-path on a vertex type `V` is an `(n + 1)`-tuple `Fin (n + 1) → V`. -/
abbrev ElemPath (V : Type u) (n : ℕ) : Type u := Fin (n + 1) → V

/-- The `i`-th face of an elementary `(n + 1)`-path, obtained by omitting vertex `i`. -/
def elemPathFace {V : Type u} {n : ℕ} (i : Fin (n + 2)) (γ : ElemPath V (n + 1)) :
    ElemPath V n := γ ∘ i.succAbove

lemma elemPathFace_def {V : Type u} {n : ℕ} (i : Fin (n + 2)) (γ : ElemPath V (n + 1)) :
    elemPathFace i γ = γ ∘ i.succAbove := rfl

@[simp, grind =] theorem elemPathFace_apply {V : Type u} {n : ℕ} (i : Fin (n + 2))
    (γ : ElemPath V (n + 1)) (k : Fin (n + 1)) : elemPathFace i γ k = γ (i.succAbove k) := rfl

/-- Simplicial face identity `d_i d_{j + 1} = d_j d_i` for `i ≤ j` on elementary paths. -/
theorem elemPathFace_elemPathFace {V : Type u} {n : ℕ} {i j : Fin (n + 2)} (hij : i ≤ j)
    (γ : ElemPath V (n + 2)) :
    elemPathFace i (elemPathFace j.succ γ) = elemPathFace j (elemPathFace i.castSucc γ) := by
  ext k; simp only [elemPathFace_apply]; congr 1; ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, apply_ite Fin.val]
  have hij' : i.val ≤ j.val := hij; have := i.isLt; have := j.isLt; have :=
    k.isLt; split_ifs <;> omega

/-- Reversal of an elementary `n`-path `(v_0, …, v_n) ↦ (v_n, …, v_0)`. -/
def elemPathRev {V : Type u} {n : ℕ} (γ : ElemPath V n) : ElemPath V n := γ ∘ Fin.rev

lemma elemPathRev_def {V : Type u} {n : ℕ} (γ : ElemPath V n) : elemPathRev γ = γ ∘ Fin.rev := rfl

@[simp, grind =] theorem elemPathRev_apply {V : Type u} {n : ℕ} (γ : ElemPath V n)
    (k : Fin (n + 1)) : elemPathRev γ k = γ k.rev := rfl

@[simp] theorem elemPathRev_elemPathRev {V : Type u} {n : ℕ} (γ : ElemPath V n) :
    elemPathRev (elemPathRev γ) = γ := by ext k; simp

theorem elemPathRev_involutive {V : Type u} {n : ℕ} :
    Function.Involutive (elemPathRev (V := V) (n := n)) := elemPathRev_elemPathRev

theorem elemPathFace_elemPathRev {V : Type u} {n : ℕ} (i : Fin (n + 2))
    (γ : ElemPath V (n + 1)) :
    elemPathFace i (elemPathRev γ) = elemPathRev (elemPathFace i.rev γ) := by
  ext k; simp [Fin.rev_succAbove]

/-- An elementary `n`-path is *regular* if no two consecutive vertices coincide. -/
def IsRegularElemPath {V : Type u} {n : ℕ} (γ : ElemPath V n) : Prop :=
  ∀ j : Fin n, γ j.castSucc ≠ γ j.succ

lemma isRegularElemPath_def {V : Type u} {n : ℕ} (γ : ElemPath V n) :
    IsRegularElemPath γ = ∀ j : Fin n, γ j.castSucc ≠ γ j.succ := rfl

@[grind =] theorem isRegularElemPath_iff {V : Type u} {n : ℕ} {γ : ElemPath V n} :
    IsRegularElemPath γ ↔ ∀ j : Fin n, γ j.castSucc ≠ γ j.succ := .rfl

@[simp] theorem isRegularElemPath_zero {V : Type u} (γ : ElemPath V 0) : IsRegularElemPath γ :=
  fun j ↦ Fin.elim0 j

@[simp] theorem isRegularElemPath_elemPathRev_iff {V : Type u} {n : ℕ} {γ : ElemPath V n} :
    IsRegularElemPath (elemPathRev γ) ↔ IsRegularElemPath γ := by
  have hfwd : ∀ {δ : ElemPath V n}, IsRegularElemPath δ → IsRegularElemPath (elemPathRev δ) := by
    intro δ hδ j heq; simp only [elemPathRev_apply, Fin.rev_castSucc, Fin.rev_succ] at heq
    exact hδ j.rev heq.symm
  exact ⟨fun h ↦ elemPathRev_elemPathRev γ ▸ hfwd h, hfwd⟩

theorem IsRegularElemPath.comp_injective {V : Type u} {W : Type*} {n : ℕ} {γ : ElemPath V n}
    (hγ : IsRegularElemPath γ) {f : V → W} (hf : Function.Injective f) :
    IsRegularElemPath (f ∘ γ) := fun j heq ↦ hγ j (hf heq)

/-- The subtype of regular elementary `n`-paths on `V`. -/
abbrev RegularElemPath (V : Type u) (n : ℕ) : Type u := {γ : ElemPath V n // IsRegularElemPath γ}

/-- Reversal of a regular elementary `n`-path. -/
def RegularElemPath.rev {V : Type u} {n : ℕ} (γ : RegularElemPath V n) : RegularElemPath V n :=
  ⟨elemPathRev γ.val, isRegularElemPath_elemPathRev_iff.mpr γ.property⟩

@[simp] theorem RegularElemPath.coe_rev {V : Type u} {n : ℕ} (γ : RegularElemPath V n) :
    (RegularElemPath.rev γ).val = elemPathRev γ.val := rfl

@[simp] theorem RegularElemPath.rev_rev {V : Type u} {n : ℕ} (γ : RegularElemPath V n) :
    RegularElemPath.rev (RegularElemPath.rev γ) = γ := Subtype.ext (elemPathRev_elemPathRev γ.val)

theorem RegularElemPath.rev_involutive {V : Type u} {n : ℕ} :
    Function.Involutive (RegularElemPath.rev (V := V) (n := n)) := RegularElemPath.rev_rev

/-- An elementary `n`-path on `V` is an *allowed regular path* in `D : Digraph V` if it is regular
and every consecutive step `(γ j.castSucc, γ j.succ)` is an arc of `D`. -/
def IsAllowedRegularPath {V : Type u} (D : Digraph V) {n : ℕ} (γ : ElemPath V n) : Prop :=
  IsRegularElemPath γ ∧ ∀ j : Fin n, D.Adj (γ j.castSucc) (γ j.succ)

lemma isAllowedRegularPath_def {V : Type u} (D : Digraph V) {n : ℕ} (γ : ElemPath V n) :
    IsAllowedRegularPath D γ =
      (IsRegularElemPath γ ∧ ∀ j : Fin n, D.Adj (γ j.castSucc) (γ j.succ)) := rfl

@[grind =] theorem isAllowedRegularPath_iff {V : Type u} {D : Digraph V} {n : ℕ}
    {γ : ElemPath V n} :
    IsAllowedRegularPath D γ ↔
      IsRegularElemPath γ ∧ ∀ j : Fin n, D.Adj (γ j.castSucc) (γ j.succ) := .rfl

@[simp] theorem isAllowedRegularPath_zero {V : Type u} (D : Digraph V) (γ : ElemPath V 0) :
    IsAllowedRegularPath D γ := ⟨isRegularElemPath_zero γ, fun j ↦ Fin.elim0 j⟩

theorem IsLoopless.isAllowedRegularPath_iff {V : Type u} {D : Digraph V} (hD : D.IsLoopless)
    {n : ℕ} {γ : ElemPath V n} :
    IsAllowedRegularPath D γ ↔ ∀ j : Fin n, D.Adj (γ j.castSucc) (γ j.succ) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ hD.ne_of_adj (h j), h⟩⟩

@[simp] theorem isAllowedRegularPath_loopless_iff {V : Type u} (D : Digraph V) {n : ℕ}
    {γ : ElemPath V n} : IsAllowedRegularPath D.loopless γ ↔ IsAllowedRegularPath D γ := by
  simp only [isAllowedRegularPath_iff, loopless_adj]
  exact ⟨fun ⟨h, ha⟩ ↦ ⟨h, fun j ↦ (ha j).1⟩, fun ⟨h, ha⟩ ↦ ⟨h, fun j ↦ ⟨ha j, h j⟩⟩⟩

@[simp] theorem isAllowedRegularPath_elemPathRev_iff {V : Type u} (D : Digraph V) {n : ℕ}
    {γ : ElemPath V n} :
    IsAllowedRegularPath D (elemPathRev γ) ↔ IsAllowedRegularPath D.reverse γ := by
  simp only [isAllowedRegularPath_iff, isRegularElemPath_elemPathRev_iff, elemPathRev_apply,
    Fin.rev_castSucc, Fin.rev_succ, reverse_adj]
  exact and_congr_right' ⟨fun h j ↦ by simpa using h j.rev, fun h j ↦ h j.rev⟩

theorem IsSymmetric.isAllowedRegularPath_elemPathRev {V : Type u} {D : Digraph V}
    (hD : D.IsSymmetric) {n : ℕ} {γ : ElemPath V n} (hγ : IsAllowedRegularPath D γ) :
    IsAllowedRegularPath D (elemPathRev γ) :=
  (isAllowedRegularPath_elemPathRev_iff D).mpr ((isSymmetric_iff_reverse_eq.mp hD).symm ▸ hγ)

end ElemPaths

/-! ### 2. Elementary Path Complex $\Lambda_\bullet(V; R)$ and Non-Regular Subchain -/

section ElemPathComplex

/-- Alternating boundary map `∂_n : (ElemPath V (n + 1) →₀ R) →ₗ[R] (ElemPath V n →₀ R)`. -/
noncomputable def elemPathBoundary (V : Type u) (R : Type v) [Ring R] (n : ℕ) :
    (ElemPath V (n + 1) →₀ R) →ₗ[R] (ElemPath V n →₀ R) :=
  Finsupp.lsum ℕ fun γ ↦
    ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.lsingle (elemPathFace i γ)

@[simp] theorem elemPathBoundary_single (V : Type u) (R : Type v) [Ring R] (n : ℕ)
    (γ : ElemPath V (n + 1)) (r : R) :
    elemPathBoundary V R n (Finsupp.single γ r) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (elemPathFace i γ) r := by
  simp [elemPathBoundary, Finsupp.lsum_single, LinearMap.sum_apply]

/-- The square of the alternating elementary path boundary vanishes (`∂_n ∘ ∂_{n + 1} = 0`). -/
theorem elemPathBoundary_comp_elemPathBoundary (V : Type u) (R : Type v) [Ring R] (n : ℕ) :
    (elemPathBoundary V R n).comp (elemPathBoundary V R (n + 1)) = 0 := by
  refine Finsupp.lhom_ext fun γ r ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, elemPathBoundary_single, map_sum,
    map_zsmul, Finset.smul_sum, smul_smul]; rw [← Finset.sum_product']
  let F : Fin (n + 3) × Fin (n + 2) → (ElemPath V n →₀ R) := fun p ↦
    ((-1 : ℤ) ^ (p.1 : ℕ) * (-1 : ℤ) ^ (p.2 : ℕ)) •
      Finsupp.single (elemPathFace p.2 (elemPathFace p.1 γ)) r
  change ∑ p ∈ Finset.univ, F p = 0
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p ↦ p.1.val ≤ p.2.val)]
  suffices hbij :
      ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) ↦ p.1.val ≤ p.2.val), F p =
        ∑ q ∈ Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) ↦ ¬ p.1.val ≤ p.2.val), -F q by
    rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]
  refine Finset.sum_nbij
    (fun p ↦ (p.2.succ, if h : p.1.val < n + 2 then ⟨p.1.val, h⟩ else 0)) ?_ ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hlt : p.1.val < n + 2 := Nat.lt_of_le_of_lt hp p.2.isLt
    simp only [hlt, ↓reduceDIte, Fin.val_succ]; omega
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have h1 : p₁.1.val < n + 2 := Nat.lt_of_le_of_lt hp₁ p₁.2.isLt
    have h2 : p₂.1.val < n + 2 := Nat.lt_of_le_of_lt hp₂ p₂.2.isLt
    simp only [h1, h2, ↓reduceDIte, Prod.ext_iff, Fin.ext_iff, Fin.val_succ] at heq
    exact Prod.ext (Fin.ext heq.2) (Fin.ext (by omega))
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hq
    have hq1 : q.1.val < n + 3 := q.1.isLt
    refine ⟨(q.2.castSucc, ⟨q.1.val - 1, by omega⟩), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
      omega
    · dsimp only; split_ifs with hlt
      · exact Prod.ext (Fin.ext (by simp only [Fin.val_succ]; omega)) (Fin.ext rfl)
      · exact (hlt q.2.isLt).elim
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hlt : p.1.val < n + 2 := Nat.lt_of_le_of_lt hp p.2.isLt
    simp only [hlt, ↓reduceDIte]; let a : Fin (n + 2) := ⟨p.1.val, hlt⟩
    have ha : a.castSucc = p.1 := Fin.ext rfl
    have hab : a ≤ p.2 := hp
    have hface : elemPathFace a (elemPathFace p.2.succ γ) =
        elemPathFace p.2 (elemPathFace p.1 γ) := ha ▸ elemPathFace_elemPathFace hab γ
    have hsign : (-1 : ℤ) ^ (p.1 : ℕ) * (-1 : ℤ) ^ (p.2 : ℕ) =
        -((-1 : ℤ) ^ (p.2.succ : ℕ) * (-1 : ℤ) ^ (a : ℕ)) := by
      rw [← pow_add, ← pow_add, Fin.val_succ]
      have hexp : (p.2.val + 1) + a.val = (p.1.val + p.2.val) + 1 := by
        change (p.2.val + 1) + p.1.val = (p.1.val + p.2.val) + 1; omega
      rw [hexp, pow_succ, mul_neg_one, neg_neg]
    dsimp only [F]; rw [hface, hsign, neg_smul]

/-- The `ℤ`-graded elementary path chain complex $\Lambda_\bullet(V; R)$. -/
@[implicit_reducible] noncomputable def elemPathChainComplex (V : Type u) (R : Type v) [Ring R] :
    ChainComplex (ModuleCat.{max u v} R) ℤ :=
  ChainComplex.of
    (fun | Int.ofNat n => ModuleCat.of R (ElemPath V n →₀ R)
         | Int.negSucc _ => ModuleCat.of R (PEmpty.{u + 1} →₀ R))
    (fun | Int.ofNat n => ModuleCat.ofHom (elemPathBoundary V R n) | Int.negSucc _ => 0)
    (fun | Int.ofNat n => ModuleCat.hom_ext (elemPathBoundary_comp_elemPathBoundary V R n)
         | Int.negSucc _ => Limits.comp_zero)

theorem elemPathChainComplex_X_nat (V : Type u) (R : Type v) [Ring R] (n : ℕ) :
    (elemPathChainComplex V R).X (n : ℤ) = ModuleCat.of R (ElemPath V n →₀ R) := rfl

@[simp] theorem elemPathChainComplex_d_nat (V : Type u) (R : Type v) [Ring R] (n : ℕ) :
    (elemPathChainComplex V R).d ((n : ℤ) + 1) (n : ℤ) =
      ModuleCat.ofHom (elemPathBoundary V R n) := by
  dsimp [elemPathChainComplex, ChainComplex.of, ChainComplex.of.d]; simp

private lemma elemPathChainComplex_d_negSucc (V : Type u) (R : Type v) [Ring R] (k : ℕ) :
    (elemPathChainComplex V R).d (Int.negSucc k + 1) (Int.negSucc k) = 0 := by
  dsimp [elemPathChainComplex, ChainComplex.of, ChainComplex.of.d]; simp

private lemma elemPathMap_comp_elemPathBoundary (R : Type v) [Ring R] {V W : Type u}
    (f : V → W) (n : ℕ) :
    (Finsupp.lmapDomain R R (fun γ : ElemPath V n ↦ f ∘ γ)).comp (elemPathBoundary V R n) =
      (elemPathBoundary W R n).comp
        (Finsupp.lmapDomain R R (fun γ : ElemPath V (n + 1) ↦ f ∘ γ)) := by
  refine Finsupp.lhom_ext fun γ r ↦ ?_
  simp only [LinearMap.comp_apply, elemPathBoundary_single, map_sum, map_zsmul,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]; rfl

/-- Covariant chain map `elemPathChainComplex V R ⟶ elemPathChainComplex W R` for `f : V → W`. -/
noncomputable def elemPathChainMap (R : Type v) [Ring R] {V W : Type u} (f : V → W) :
    elemPathChainComplex V R ⟶ elemPathChainComplex W R :=
  ChainComplex.ofHom
    (fun | Int.ofNat n => ModuleCat.ofHom (Finsupp.lmapDomain R R (fun γ : ElemPath V n ↦ f ∘ γ))
         | Int.negSucc _ => 𝟙 _)
    (fun | Int.ofNat n => by
           rw [Int.ofNat_eq_natCast, elemPathChainComplex_d_nat, elemPathChainComplex_d_nat]
           exact ModuleCat.hom_ext (elemPathMap_comp_elemPathBoundary R f n).symm
         | Int.negSucc _ => by simp [elemPathChainComplex_d_negSucc])

@[simp] theorem elemPathChainMap_id (V : Type u) (R : Type v) [Ring R] :
    elemPathChainMap R (id : V → V) = 𝟙 (elemPathChainComplex V R) := by
  refine HomologicalComplex.Hom.ext (funext fun | Int.ofNat n => ?_ | Int.negSucc _ => rfl)
  exact ModuleCat.hom_ext (Finsupp.lmapDomain_id (α := ElemPath V n) (M := R) (R := R))

theorem elemPathChainMap_comp (R : Type v) [Ring R] {U V W : Type u} (f : U → V) (g : V → W) :
    elemPathChainMap R (g ∘ f) = elemPathChainMap R f ≫ elemPathChainMap R g := by
  refine HomologicalComplex.Hom.ext (funext fun
    | Int.ofNat n => ModuleCat.hom_ext (Finsupp.lmapDomain_comp R R
        (fun γ : ElemPath U n ↦ f ∘ γ) (fun γ : ElemPath V n ↦ g ∘ γ))
    | Int.negSucc _ => (Category.id_comp _).symm)

/-- Graded `R`-submodule $I_\bullet(V; R)$ supported on non-regular elementary paths. -/
noncomputable def nonRegularPathSubmodule (V : Type u) (R : Type v) [Ring R] :
    ∀ q : ℤ, Submodule R ((elemPathChainComplex V R).X q)
  | Int.ofNat n => Finsupp.supported R R {γ : ElemPath V n | ¬ IsRegularElemPath γ}
  | Int.negSucc _ => ⊥

@[grind =] theorem mem_nonRegularPathSubmodule_iff {V : Type u} {R : Type v} [Ring R]
    {n : ℕ} {c : ElemPath V n →₀ R} :
    c ∈ nonRegularPathSubmodule V R (n : ℤ) ↔
      ∀ γ : ElemPath V n, IsRegularElemPath γ → c γ = 0 := by
  change c ∈ Finsupp.supported R R {γ : ElemPath V n | ¬ IsRegularElemPath γ} ↔ _
  rw [Finsupp.mem_supported']; simp only [Set.mem_ofPred_eq, Classical.not_not]

theorem nonRegularPathSubmodule_eq_span (V : Type u) (R : Type v) [Ring R] (n : ℕ) :
    nonRegularPathSubmodule V R (n : ℤ) =
      Submodule.span R
        ((fun γ : ElemPath V n ↦ Finsupp.single γ (1 : R)) '' {γ | ¬ IsRegularElemPath γ}) :=
  Finsupp.supported_eq_span_single (R := R) _

private lemma elemPathFace_castSucc_eq_succ {V : Type u} {n : ℕ} {γ : ElemPath V (n + 1)}
    {j : Fin (n + 1)} (hj : γ j.castSucc = γ j.succ) :
    elemPathFace j.castSucc γ = elemPathFace j.succ γ := by
  have hjlt : j.castSucc < j.succ := by simp [Fin.lt_def]
  ext k; rcases lt_trichotomy k j with hlt | rfl | hgt
  · rw [elemPathFace_apply, elemPathFace_apply,
      Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt),
      Fin.succAbove_of_castSucc_lt _ _ ((Fin.castSucc_lt_castSucc_iff.mpr hlt).trans hjlt)]
  · rw [elemPathFace_apply, elemPathFace_apply, Fin.succAbove_of_le_castSucc _ _ le_rfl,
      Fin.succAbove_of_castSucc_lt _ _ hjlt, hj]
  · rw [elemPathFace_apply, elemPathFace_apply,
      Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hgt.le),
      Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt)]

private lemma not_isRegularElemPath_elemPathFace_of_ne {V : Type u} {n : ℕ}
    {γ : ElemPath V (n + 1)} {j : Fin (n + 1)} (hj : γ j.castSucc = γ j.succ)
    {i : Fin (n + 2)} (hi1 : i ≠ j.castSucc) (hi2 : i ≠ j.succ) :
    ¬ IsRegularElemPath (elemPathFace i γ) := by
  have hne1 : i.val ≠ j.val := fun h ↦ hi1 (Fin.ext h)
  have hne2 : i.val ≠ j.val + 1 := fun h ↦ hi2 (Fin.ext h)
  have := i.isLt; have := j.isLt
  intro hreg; let k : Fin n := ⟨if i.val < j.val then j.val - 1 else j.val, by split_ifs <;> omega⟩
  refine hreg k ?_; simp only [elemPathFace_apply]
  have hk1 : i.succAbove k.castSucc = j.castSucc := by
    dsimp only [k]; ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, apply_ite Fin.val]
    split_ifs <;> omega
  have hk2 : i.succAbove k.succ = j.succ := by
    dsimp only [k]; ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, apply_ite Fin.val]
    split_ifs <;> omega
  rw [hk1, hk2, hj]

private lemma elemPathBoundary_mem_nonRegularPathSubmodule {V : Type u} {R : Type v} [Ring R]
    {n : ℕ} {c : ElemPath V (n + 1) →₀ R}
    (hc : c ∈ nonRegularPathSubmodule V R ((n + 1 : ℕ) : ℤ)) :
    elemPathBoundary V R n c ∈ nonRegularPathSubmodule V R (n : ℤ) := by
  suffices hle :
      (nonRegularPathSubmodule V R ((n + 1 : ℕ) : ℤ)).map (elemPathBoundary V R n) ≤
        nonRegularPathSubmodule V R (n : ℤ) from hle (Submodule.mem_map_of_mem hc)
  rw [nonRegularPathSubmodule_eq_span, Submodule.map_span_le]; rintro _ ⟨γ, hγ, rfl⟩
  simp only [Set.mem_ofPred_eq, isRegularElemPath_iff] at hγ; push Not at hγ
  obtain ⟨j, hj⟩ := hγ; rw [elemPathBoundary_single]
  let g : Fin (n + 2) → (ElemPath V n →₀ R) := fun i ↦
    ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (elemPathFace i γ) (1 : R)
  change ∑ i ∈ Finset.univ, g i ∈ nonRegularPathSubmodule V R (n : ℤ)
  have hne : j.castSucc ≠ j.succ := by simp [Fin.ext_iff]
  rw [← Finset.add_sum_erase _ g (Finset.mem_univ j.castSucc),
    ← Finset.add_sum_erase _ g (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j.succ⟩),
    ← add_assoc]
  have hcancel : g j.castSucc + g j.succ = 0 := by
    dsimp only [g]
    rw [elemPathFace_castSucc_eq_succ hj, ← add_smul, Fin.val_castSucc, Fin.val_succ, pow_succ,
      mul_neg_one, add_neg_cancel, zero_smul]
  rw [hcancel, zero_add]; refine Submodule.sum_mem _ fun i hi ↦ ?_
  have hi2 : i ≠ j.succ := (Finset.mem_erase.mp hi).1
  have hi1 : i ≠ j.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
  exact zsmul_mem (Finsupp.single_mem_supported R 1
    (not_isRegularElemPath_elemPathFace_of_ne hj hi1 hi2)) _

/-- The non-regular submodule $I_\bullet(V; R)$ is a subchain of `elemPathChainComplex V R`
(Grigor'yan–Lin–Muranov–Yau, Lemma 2.9(a)). -/
theorem isSubchain_nonRegularPathSubmodule (V : Type u) (R : Type v) [Ring R] :
    ChainComplex.IsSubchain (elemPathChainComplex V R) (nonRegularPathSubmodule V R) := by
  suffices hall : ∀ (i j : ℤ) (x : (elemPathChainComplex V R).X i),
      x ∈ nonRegularPathSubmodule V R i →
        ((elemPathChainComplex V R).d i j).hom x ∈ nonRegularPathSubmodule V R j from
    ChainComplex.isSubchain_iff.mpr fun q x hx ↦ hall q (q - 1) x hx
  intro i j x hx; by_cases hij : i = j + 1
  · subst hij; cases j with
    | ofNat n =>
      change ((elemPathChainComplex V R).d ((n : ℤ) + 1) (n : ℤ)).hom x ∈
        nonRegularPathSubmodule V R (n : ℤ)
      rw [elemPathChainComplex_d_nat]; exact elemPathBoundary_mem_nonRegularPathSubmodule hx
    | negSucc _ =>
      rw [elemPathChainComplex_d_negSucc]; exact (nonRegularPathSubmodule V R _).zero_mem
  · rw [(elemPathChainComplex V R).shape i j (by simp [ComplexShape.down_Rel]; omega)]
    exact (nonRegularPathSubmodule V R j).zero_mem

end ElemPathComplex

/-! ### 3. Regular Path Complex $\mathcal{R}_\bullet(V; R)$ and Quotient Isomorphism -/

section RegularPathComplex

/-- Canonical `R`-linear projection discarding non-regular basis paths. -/
noncomputable def elemToRegularProj (V : Type u) (R : Type v) [Ring R] (n : ℕ) :
    (ElemPath V n →₀ R) →ₗ[R] (RegularElemPath V n →₀ R) :=
  Finsupp.lsubtypeDomain {γ : ElemPath V n | IsRegularElemPath γ}

@[simp] theorem elemToRegularProj_apply (V : Type u) (R : Type v) [Ring R] (n : ℕ)
    (c : ElemPath V n →₀ R) (x : RegularElemPath V n) : elemToRegularProj V R n c x = c x.val := rfl

theorem elemToRegularProj_single (V : Type u) (R : Type v) [Ring R] (n : ℕ)
    (γ : ElemPath V n) (r : R) [Decidable (IsRegularElemPath γ)] :
    elemToRegularProj V R n (Finsupp.single γ r) =
      if h : IsRegularElemPath γ then Finsupp.single ⟨γ, h⟩ r else 0 := by
  classical
  ext ⟨δ, hδ⟩; split_ifs with h
  · simp [Finsupp.single_apply, Subtype.ext_iff]
  · simp only [elemToRegularProj_apply, zero_apply, Finsupp.single_apply, ite_eq_right_iff]
    rintro rfl; exact (h hδ).elim

/-- Canonical `R`-linear section extending regular chains by zero on non-regular paths. -/
noncomputable def regularToElemIncl (V : Type u) (R : Type v) [Ring R] (n : ℕ) :
    (RegularElemPath V n →₀ R) →ₗ[R] (ElemPath V n →₀ R) :=
  Finsupp.lmapDomain R R Subtype.val

@[simp] theorem regularToElemIncl_single (V : Type u) (R : Type v) [Ring R] (n : ℕ)
    (x : RegularElemPath V n) (r : R) :
    regularToElemIncl V R n (Finsupp.single x r) = Finsupp.single x.val r :=
  Finsupp.mapDomain_single

@[simp] theorem elemToRegularProj_comp_regularToElemIncl (V : Type u) (R : Type v) [Ring R]
    (n : ℕ) : (elemToRegularProj V R n).comp (regularToElemIncl V R n) = LinearMap.id := by
  classical
  refine Finsupp.lhom_ext fun x r ↦ ?_; ext y; simp [Finsupp.single_apply, Subtype.ext_iff]

private lemma cancel_elemToRegularProj {V : Type u} {R : Type v} [Ring R] {n : ℕ}
    {M : Type*} [AddCommMonoid M] [Module R M] {L₁ L₂ : (RegularElemPath V n →₀ R) →ₗ[R] M}
    (h : L₁.comp (elemToRegularProj V R n) = L₂.comp (elemToRegularProj V R n)) : L₁ = L₂ := by
  calc L₁ = (L₁.comp (elemToRegularProj V R n)).comp (regularToElemIncl V R n) := by
         rw [LinearMap.comp_assoc, elemToRegularProj_comp_regularToElemIncl, LinearMap.comp_id]
    _ = L₂ := by
         rw [h, LinearMap.comp_assoc, elemToRegularProj_comp_regularToElemIncl, LinearMap.comp_id]

theorem surjective_elemToRegularProj (V : Type u) (R : Type v) [Ring R] (n : ℕ) :
    Function.Surjective (elemToRegularProj V R n) :=
  Function.RightInverse.surjective
    (LinearMap.congr_fun (elemToRegularProj_comp_regularToElemIncl V R n))

theorem ker_elemToRegularProj (V : Type u) (R : Type v) [Ring R] (n : ℕ) :
    LinearMap.ker (elemToRegularProj V R n) = nonRegularPathSubmodule V R (n : ℤ) := by
  ext c; rw [LinearMap.mem_ker, mem_nonRegularPathSubmodule_iff]
  exact ⟨fun h γ hγ ↦ DFunLike.congr_fun h ⟨γ, hγ⟩, fun h ↦ Finsupp.ext fun ⟨γ, hγ⟩ ↦ h γ hγ⟩

private lemma elemToRegularProj_comp_of_mapsTo {V W : Type u} {R : Type v} [Ring R] {m n : ℕ}
    (L : (ElemPath V m →₀ R) →ₗ[R] (ElemPath W n →₀ R))
    (hL : ∀ {c}, c ∈ nonRegularPathSubmodule V R (m : ℤ) →
      L c ∈ nonRegularPathSubmodule W R (n : ℤ)) :
    (elemToRegularProj W R n).comp L =
      ((elemToRegularProj W R n).comp (L.comp (regularToElemIncl V R m))).comp
        (elemToRegularProj V R m) := by
  refine LinearMap.ext fun c ↦ ?_
  have hmem : c - regularToElemIncl V R m (elemToRegularProj V R m c) ∈
      nonRegularPathSubmodule V R (m : ℤ) := by
    rw [← ker_elemToRegularProj, LinearMap.mem_ker, map_sub,
      ← LinearMap.comp_apply (elemToRegularProj V R m),
      elemToRegularProj_comp_regularToElemIncl, LinearMap.id_apply, sub_self]
  have hd : L (c - regularToElemIncl V R m (elemToRegularProj V R m c)) ∈
      LinearMap.ker (elemToRegularProj W R n) := (ker_elemToRegularProj W R n).symm ▸ hL hmem
  rw [LinearMap.mem_ker, map_sub, map_sub, sub_eq_zero] at hd; exact hd

/-- Submodule of `ElemPath V n →₀ R` supported on regular elementary `n`-paths. -/
noncomputable def regularAsElemSubmodule (V : Type u) (R : Type v) [Ring R] (n : ℕ) :
    Submodule R ((elemPathChainComplex V R).X (n : ℤ)) :=
  Finsupp.supported R R {γ : ElemPath V n | IsRegularElemPath γ}

theorem isCompl_regularAsElemSubmodule_nonRegularPathSubmodule (V : Type u) (R : Type v) [Ring R]
    (n : ℕ) : IsCompl (regularAsElemSubmodule V R n) (nonRegularPathSubmodule V R (n : ℤ)) :=
  ⟨Finsupp.disjoint_supported_supported disjoint_compl_right,
    Finsupp.codisjoint_supported_supported (codisjoint_iff.mpr (Set.union_compl_self _))⟩

/-- Regular path boundary induced on regular elementary paths by dropping non-regular faces. -/
noncomputable def regularPathBoundary (V : Type u) (R : Type v) [Ring R] (n : ℕ) :
    (RegularElemPath V (n + 1) →₀ R) →ₗ[R] (RegularElemPath V n →₀ R) :=
  (elemToRegularProj V R n).comp ((elemPathBoundary V R n).comp (regularToElemIncl V R (n + 1)))

theorem regularPathBoundary_single (V : Type u) (R : Type v) [Ring R] (n : ℕ)
    (γ : RegularElemPath V (n + 1)) (r : R)
    [∀ i : Fin (n + 2), Decidable (IsRegularElemPath (elemPathFace i γ.val))] :
    regularPathBoundary V R n (Finsupp.single γ r) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        if h : IsRegularElemPath (elemPathFace i γ.val) then
          Finsupp.single ⟨elemPathFace i γ.val, h⟩ r
        else 0 := by
  simp only [regularPathBoundary, LinearMap.comp_apply, regularToElemIncl_single,
    elemPathBoundary_single, map_sum, map_zsmul, elemToRegularProj_single]

theorem elemToRegularProj_comp_elemPathBoundary (V : Type u) (R : Type v) [Ring R] (n : ℕ) :
    (elemToRegularProj V R n).comp (elemPathBoundary V R n) =
      (regularPathBoundary V R n).comp (elemToRegularProj V R (n + 1)) :=
  elemToRegularProj_comp_of_mapsTo _ elemPathBoundary_mem_nonRegularPathSubmodule

theorem regularPathBoundary_comp_regularPathBoundary (V : Type u) (R : Type v) [Ring R] (n : ℕ) :
    (regularPathBoundary V R n).comp (regularPathBoundary V R (n + 1)) = 0 := by
  refine cancel_elemToRegularProj ?_
  rw [LinearMap.comp_assoc, ← elemToRegularProj_comp_elemPathBoundary, ← LinearMap.comp_assoc,
    ← elemToRegularProj_comp_elemPathBoundary, LinearMap.comp_assoc,
    elemPathBoundary_comp_elemPathBoundary, LinearMap.comp_zero, LinearMap.zero_comp]

/-- The `ℤ`-graded regular path chain complex $\mathcal{R}_\bullet(V; R)$. -/
@[implicit_reducible] noncomputable def regularPathChainComplex (V : Type u) (R : Type v)
    [Ring R] : ChainComplex (ModuleCat.{max u v} R) ℤ :=
  ChainComplex.of
    (fun | Int.ofNat n => ModuleCat.of R (RegularElemPath V n →₀ R)
         | Int.negSucc _ => ModuleCat.of R (PEmpty.{u + 1} →₀ R))
    (fun | Int.ofNat n => ModuleCat.ofHom (regularPathBoundary V R n) | Int.negSucc _ => 0)
    (fun | Int.ofNat n => ModuleCat.hom_ext (regularPathBoundary_comp_regularPathBoundary V R n)
         | Int.negSucc _ => Limits.comp_zero)

theorem regularPathChainComplex_X_nat (V : Type u) (R : Type v) [Ring R] (n : ℕ) :
    (regularPathChainComplex V R).X (n : ℤ) = ModuleCat.of R (RegularElemPath V n →₀ R) := rfl

@[simp] theorem regularPathChainComplex_d_nat (V : Type u) (R : Type v) [Ring R] (n : ℕ) :
    (regularPathChainComplex V R).d ((n : ℤ) + 1) (n : ℤ) =
      ModuleCat.ofHom (regularPathBoundary V R n) := by
  dsimp [regularPathChainComplex, ChainComplex.of, ChainComplex.of.d]; simp

private lemma regularPathChainComplex_d_negSucc (V : Type u) (R : Type v) [Ring R] (k : ℕ) :
    (regularPathChainComplex V R).d (Int.negSucc k + 1) (Int.negSucc k) = 0 := by
  dsimp [regularPathChainComplex, ChainComplex.of, ChainComplex.of.d]; simp

/-- Canonical surjective chain projection onto `regularPathChainComplex V R`. -/
noncomputable def elemToRegularChainMap (V : Type u) (R : Type v) [Ring R] :
    elemPathChainComplex V R ⟶ regularPathChainComplex V R :=
  ChainComplex.ofHom
    (fun | Int.ofNat n => ModuleCat.ofHom (elemToRegularProj V R n) | Int.negSucc _ => 𝟙 _)
    (fun | Int.ofNat n => by
           rw [Int.ofNat_eq_natCast, elemPathChainComplex_d_nat, regularPathChainComplex_d_nat]
           exact ModuleCat.hom_ext (elemToRegularProj_comp_elemPathBoundary V R n).symm
         | Int.negSucc _ => by
           simp [elemPathChainComplex_d_negSucc, regularPathChainComplex_d_negSucc])

/-- Canonical `R`-linear equivalence identifying $\Lambda_n(V; R) / I_n(V; R)$ with
`RegularElemPath V n →₀ R`. -/
noncomputable def elemQuotNonRegularLinearEquiv (V : Type u) (R : Type v) [Ring R] (n : ℕ) :
    ((elemPathChainComplex V R).X (n : ℤ) ⧸ nonRegularPathSubmodule V R (n : ℤ)) ≃ₗ[R]
      (RegularElemPath V n →₀ R) :=
  ((nonRegularPathSubmodule V R (n : ℤ)).quotEquivOfEq _ (ker_elemToRegularProj V R n).symm).trans
    (LinearMap.quotKerEquivOfSurjective (elemToRegularProj V R n)
      (surjective_elemToRegularProj V R n))

@[simp] theorem elemQuotNonRegularLinearEquiv_mk (V : Type u) (R : Type v) [Ring R] (n : ℕ)
    (c : (elemPathChainComplex V R).X (n : ℤ)) :
    elemQuotNonRegularLinearEquiv V R n (Submodule.Quotient.mk c) =
      elemToRegularProj V R n c := rfl

private lemma elemPathMap_mem_nonRegularPathSubmodule (R : Type v) [Ring R] {V W : Type u}
    (f : V → W) {n : ℕ} {c : ElemPath V n →₀ R} (hc : c ∈ nonRegularPathSubmodule V R (n : ℤ)) :
    Finsupp.lmapDomain R R (fun γ : ElemPath V n ↦ f ∘ γ) c ∈
      nonRegularPathSubmodule W R (n : ℤ) := by
  suffices hle :
      (nonRegularPathSubmodule V R (n : ℤ)).map
          (Finsupp.lmapDomain R R (fun γ : ElemPath V n ↦ f ∘ γ)) ≤
        nonRegularPathSubmodule W R (n : ℤ) from hle (Submodule.mem_map_of_mem hc)
  rw [nonRegularPathSubmodule_eq_span, Submodule.map_span_le]; rintro _ ⟨γ, hγ, rfl⟩
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  exact Finsupp.single_mem_supported R 1 fun hreg ↦ hγ fun j heq ↦ hreg j (congrArg f heq)

/-- Degree-`n` pushforward on regular chains induced by `f : V → W`. -/
noncomputable def regularPathMap (R : Type v) [Ring R] {V W : Type u} (f : V → W) (n : ℕ) :
    (RegularElemPath V n →₀ R) →ₗ[R] (RegularElemPath W n →₀ R) :=
  (elemToRegularProj W R n).comp
    ((Finsupp.lmapDomain R R (fun γ : ElemPath V n ↦ f ∘ γ)).comp (regularToElemIncl V R n))

private lemma elemToRegularProj_comp_elemPathMap (R : Type v) [Ring R] {V W : Type u}
    (f : V → W) (n : ℕ) :
    (elemToRegularProj W R n).comp (Finsupp.lmapDomain R R (fun γ : ElemPath V n ↦ f ∘ γ)) =
      (regularPathMap R f n).comp (elemToRegularProj V R n) :=
  elemToRegularProj_comp_of_mapsTo _ (elemPathMap_mem_nonRegularPathSubmodule R f)

private lemma regularPathMap_comp_regularPathBoundary (R : Type v) [Ring R] {V W : Type u}
    (f : V → W) (n : ℕ) :
    (regularPathMap R f n).comp (regularPathBoundary V R n) =
      (regularPathBoundary W R n).comp (regularPathMap R f (n + 1)) := by
  refine cancel_elemToRegularProj ?_
  rw [LinearMap.comp_assoc, ← elemToRegularProj_comp_elemPathBoundary, ← LinearMap.comp_assoc,
    ← elemToRegularProj_comp_elemPathMap, LinearMap.comp_assoc,
    elemPathMap_comp_elemPathBoundary, ← LinearMap.comp_assoc,
    elemToRegularProj_comp_elemPathBoundary, LinearMap.comp_assoc,
    elemToRegularProj_comp_elemPathMap, ← LinearMap.comp_assoc]

/-- Covariant chain map `regularPathChainComplex V R ⟶ regularPathChainComplex W R` for `f`. -/
noncomputable def regularPathChainMap (R : Type v) [Ring R] {V W : Type u} (f : V → W) :
    regularPathChainComplex V R ⟶ regularPathChainComplex W R :=
  ChainComplex.ofHom
    (fun | Int.ofNat n => ModuleCat.ofHom (regularPathMap R f n) | Int.negSucc _ => 𝟙 _)
    (fun | Int.ofNat n => by
           rw [Int.ofNat_eq_natCast, regularPathChainComplex_d_nat, regularPathChainComplex_d_nat]
           exact ModuleCat.hom_ext (regularPathMap_comp_regularPathBoundary R f n).symm
         | Int.negSucc _ => by simp [regularPathChainComplex_d_negSucc])

theorem regularPathChainMap_f_nat_single (R : Type v) [Ring R] {V W : Type u} (f : V → W)
    (n : ℕ) (γ : RegularElemPath V n) (r : R) [Decidable (IsRegularElemPath (f ∘ γ.val))] :
    ((regularPathChainMap R f).f (n : ℤ)).hom (Finsupp.single γ r) =
      if h : IsRegularElemPath (f ∘ γ.val) then Finsupp.single ⟨f ∘ γ.val, h⟩ r else 0 := by
  change elemToRegularProj W R n (Finsupp.lmapDomain R R (fun δ : ElemPath V n ↦ f ∘ δ)
    (regularToElemIncl V R n (Finsupp.single γ r))) = _
  rw [regularToElemIncl_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    elemToRegularProj_single]

@[reassoc] theorem elemToRegularChainMap_naturality (R : Type v) [Ring R] {V W : Type u}
    (f : V → W) :
    elemPathChainMap R f ≫ elemToRegularChainMap W R =
      elemToRegularChainMap V R ≫ regularPathChainMap R f := by
  refine HomologicalComplex.Hom.ext (funext fun
    | Int.ofNat n => ModuleCat.hom_ext (elemToRegularProj_comp_elemPathMap R f n)
    | Int.negSucc _ => (Category.comp_id _).trans (Category.id_comp _).symm)

@[simp] theorem regularPathChainMap_id (V : Type u) (R : Type v) [Ring R] :
    regularPathChainMap R (id : V → V) = 𝟙 (regularPathChainComplex V R) := by
  refine HomologicalComplex.Hom.ext (funext fun | Int.ofNat n => ?_ | Int.negSucc _ => rfl)
  apply ModuleCat.hom_ext; change regularPathMap R (id : V → V) n = LinearMap.id
  have hid : (fun γ : ElemPath V n ↦ (id : V → V) ∘ γ) = id := rfl
  rw [regularPathMap, hid, Finsupp.lmapDomain_id, LinearMap.id_comp,
    elemToRegularProj_comp_regularToElemIncl]

theorem regularPathChainMap_comp (R : Type v) [Ring R] {U V W : Type u} (f : U → V) (g : V → W) :
    regularPathChainMap R (g ∘ f) = regularPathChainMap R f ≫ regularPathChainMap R g := by
  refine HomologicalComplex.Hom.ext (funext fun
    | Int.ofNat n => ?_ | Int.negSucc _ => (Category.id_comp _).symm)
  apply ModuleCat.hom_ext
  change regularPathMap R (g ∘ f) n = (regularPathMap R g n).comp (regularPathMap R f n)
  refine cancel_elemToRegularProj ?_
  rw [← elemToRegularProj_comp_elemPathMap, LinearMap.comp_assoc,
    ← elemToRegularProj_comp_elemPathMap, ← LinearMap.comp_assoc,
    ← elemToRegularProj_comp_elemPathMap, LinearMap.comp_assoc]
  congr 1; exact Finsupp.lmapDomain_comp R R
    (fun γ : ElemPath U n ↦ f ∘ γ) (fun γ : ElemPath V n ↦ g ∘ γ)

theorem injective_regularPathChainMap_f (R : Type v) [Ring R] {V W : Type u} {f : V → W}
    (hf : Function.Injective f) (q : ℤ) :
    Function.Injective ((regularPathChainMap R f).f q) := by
  cases q with
  | ofNat n =>
    classical
    rw [Int.ofNat_eq_natCast]
    let g : RegularElemPath V n → RegularElemPath W n :=
      fun x ↦ ⟨f ∘ x.val, x.property.comp_injective hf⟩
    have hg : Function.Injective g := fun x y hxy ↦
      Subtype.ext (funext fun k ↦ hf (congrFun (congrArg Subtype.val hxy) k))
    have heq : ((regularPathChainMap R f).f (n : ℤ)).hom = Finsupp.lmapDomain R R g := by
      refine Finsupp.lhom_ext fun x r ↦ ?_; have hfx := x.property.comp_injective hf
      rw [regularPathChainMap_f_nat_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      simp only [hfx, ↓reduceDIte, g]
    change Function.Injective (((regularPathChainMap R f).f (n : ℤ)).hom)
    rw [heq]; exact Finsupp.mapDomain_injective hg
  | negSucc _ => exact Function.injective_id

end RegularPathComplex

/-! ### 4. Orientation-Signed Path Reversal $\mathbb{Z}_2$-Action & Unsigned Counterexample -/

section ReversalAction

/-- Orientation sign `(-1) ^ (n * (n + 1) / 2)` making path reversal a chain map in degree `n`. -/
def pathRevSign (n : ℕ) : ℤ := (-1 : ℤ) ^ (n * (n + 1) / 2)

lemma pathRevSign_def (n : ℕ) : pathRevSign n = (-1 : ℤ) ^ (n * (n + 1) / 2) := rfl

@[simp] theorem pathRevSign_mul_self (n : ℕ) : pathRevSign n * pathRevSign n = 1 := by
  rw [pathRevSign, ← pow_add, ← two_mul, pow_mul]; norm_num

private lemma pathRevSign_succ_mul_rev (n : ℕ) (i : Fin (n + 2)) :
    pathRevSign (n + 1) * (-1 : ℤ) ^ (i.rev : ℕ) = pathRevSign n * (-1 : ℤ) ^ (i : ℕ) := by
  rw [pathRevSign, pathRevSign, ← pow_add, ← pow_add]
  have hdiv : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
    rw [show (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) by ring]
    exact Nat.add_mul_div_left _ _ (by positivity)
  have := Fin.add_rev_cast i
  have hexp : (n + 1) * (n + 2) / 2 + i.rev.val = (n * (n + 1) / 2 + i.val) + 2 * i.rev.val := by
    omega
  rw [hexp, pow_add, pow_mul]; norm_num

private lemma elemPathRevMap_comp_self (V : Type u) (R : Type v) [Ring R] (n : ℕ) :
    (pathRevSign n • Finsupp.lmapDomain R R (elemPathRev (V := V) (n := n))).comp
        (pathRevSign n • Finsupp.lmapDomain R R (elemPathRev (V := V) (n := n))) =
      LinearMap.id := by
  refine Finsupp.lhom_ext fun γ r ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_zsmul, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, elemPathRev_elemPathRev, smul_smul, pathRevSign_mul_self, one_smul,
    LinearMap.id_apply]

private lemma regularPathRevMap_comp_self (V : Type u) (R : Type v) [Ring R] (n : ℕ) :
    (pathRevSign n • Finsupp.lmapDomain R R (RegularElemPath.rev (V := V) (n := n))).comp
        (pathRevSign n • Finsupp.lmapDomain R R (RegularElemPath.rev (V := V) (n := n))) =
      LinearMap.id := by
  refine Finsupp.lhom_ext fun γ r ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_zsmul, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, RegularElemPath.rev_rev, smul_smul, pathRevSign_mul_self, one_smul,
    LinearMap.id_apply]

private lemma elemToRegularProj_comp_elemPathRevMap (V : Type u) (R : Type v) [Ring R] (n : ℕ) :
    (elemToRegularProj V R n).comp
        (pathRevSign n • Finsupp.lmapDomain R R (elemPathRev (V := V) (n := n))) =
      (pathRevSign n • Finsupp.lmapDomain R R (RegularElemPath.rev (V := V) (n := n))).comp
        (elemToRegularProj V R n) := by
  classical
  refine Finsupp.lhom_ext fun γ r ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, elemToRegularProj_single, map_zsmul]
  congr 1; by_cases h : IsRegularElemPath γ
  · have hrev := isRegularElemPath_elemPathRev_iff.mpr h
    simp only [h, hrev, ↓reduceDIte, Finsupp.mapDomain_single]; rfl
  · have hrev := mt isRegularElemPath_elemPathRev_iff.mp h
    simp only [h, hrev, ↓reduceDIte, Finsupp.mapDomain_zero]

private lemma elemPathRevMap_comp_elemPathBoundary (V : Type u) (R : Type v) [Ring R] (n : ℕ) :
    (pathRevSign n • Finsupp.lmapDomain R R (elemPathRev (V := V) (n := n))).comp
        (elemPathBoundary V R n) =
      (elemPathBoundary V R n).comp
        (pathRevSign (n + 1) • Finsupp.lmapDomain R R (elemPathRev (V := V) (n := n + 1))) := by
  refine Finsupp.lhom_ext fun γ r ↦ ?_
  simp only [LinearMap.comp_apply, elemPathBoundary_single, LinearMap.smul_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_sum, map_zsmul, Finset.smul_sum,
    smul_smul, elemPathFace_elemPathRev]
  refine (Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_).symm
  simp only [Fin.revPerm_apply]; congr 1
  simpa only [Fin.rev_rev, mul_comm (pathRevSign n)] using pathRevSign_succ_mul_rev n i.rev

private lemma regularPathRevMap_comp_regularPathBoundary (V : Type u) (R : Type v) [Ring R]
    (n : ℕ) :
    (pathRevSign n • Finsupp.lmapDomain R R (RegularElemPath.rev (V := V) (n := n))).comp
        (regularPathBoundary V R n) =
      (regularPathBoundary V R n).comp
        (pathRevSign (n + 1) •
          Finsupp.lmapDomain R R (RegularElemPath.rev (V := V) (n := n + 1))) := by
  refine cancel_elemToRegularProj ?_
  rw [LinearMap.comp_assoc, ← elemToRegularProj_comp_elemPathBoundary, ← LinearMap.comp_assoc,
    ← elemToRegularProj_comp_elemPathRevMap, LinearMap.comp_assoc,
    elemPathRevMap_comp_elemPathBoundary, ← LinearMap.comp_assoc,
    elemToRegularProj_comp_elemPathBoundary, LinearMap.comp_assoc,
    elemToRegularProj_comp_elemPathRevMap, ← LinearMap.comp_assoc]

private lemma elemPathMap_comp_elemPathRevMap (R : Type v) [Ring R] {V W : Type u}
    (f : V → W) (n : ℕ) :
    (Finsupp.lmapDomain R R (fun δ : ElemPath V n ↦ f ∘ δ)).comp
        (pathRevSign n • Finsupp.lmapDomain R R (elemPathRev (V := V) (n := n))) =
      (pathRevSign n • Finsupp.lmapDomain R R (elemPathRev (V := W) (n := n))).comp
        (Finsupp.lmapDomain R R (fun δ : ElemPath V n ↦ f ∘ δ)) := by
  refine Finsupp.lhom_ext fun γ r ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_zsmul, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]; rfl

/-- Orientation-signed path-reversal chain involution on `elemPathChainComplex V R`. -/
noncomputable def elemPathRevChainMap (V : Type u) (R : Type v) [Ring R] :
    elemPathChainComplex V R ⟶ elemPathChainComplex V R :=
  ChainComplex.ofHom
    (fun | Int.ofNat n =>
           ModuleCat.ofHom (pathRevSign n • Finsupp.lmapDomain R R (elemPathRev (V := V) (n := n)))
         | Int.negSucc _ => 𝟙 _)
    (fun | Int.ofNat n => by
           rw [Int.ofNat_eq_natCast, elemPathChainComplex_d_nat]
           exact ModuleCat.hom_ext (elemPathRevMap_comp_elemPathBoundary V R n).symm
         | Int.negSucc _ => by simp [elemPathChainComplex_d_negSucc])

/-- Orientation-signed path-reversal chain involution on `regularPathChainComplex V R`. -/
noncomputable def regularPathRevChainMap (V : Type u) (R : Type v) [Ring R] :
    regularPathChainComplex V R ⟶ regularPathChainComplex V R :=
  ChainComplex.ofHom
    (fun | Int.ofNat n =>
           ModuleCat.ofHom
             (pathRevSign n • Finsupp.lmapDomain R R (RegularElemPath.rev (V := V) (n := n)))
         | Int.negSucc _ => 𝟙 _)
    (fun | Int.ofNat n => by
           rw [Int.ofNat_eq_natCast, regularPathChainComplex_d_nat]
           exact ModuleCat.hom_ext (regularPathRevMap_comp_regularPathBoundary V R n).symm
         | Int.negSucc _ => by simp [regularPathChainComplex_d_negSucc])

@[simp] theorem regularPathRevChainMap_f_nat_single (V : Type u) (R : Type v) [Ring R] (n : ℕ)
    (γ : RegularElemPath V n) (r : R) :
    ((regularPathRevChainMap V R).f (n : ℤ)).hom (Finsupp.single γ r) =
      pathRevSign n • Finsupp.single γ.rev r := by
  change pathRevSign n • Finsupp.mapDomain RegularElemPath.rev (Finsupp.single γ r) = _
  rw [Finsupp.mapDomain_single]

@[simp, reassoc] theorem elemPathRevChainMap_comp_self (V : Type u) (R : Type v) [Ring R] :
    elemPathRevChainMap V R ≫ elemPathRevChainMap V R = 𝟙 (elemPathChainComplex V R) := by
  refine HomologicalComplex.Hom.ext (funext fun
    | Int.ofNat n => ModuleCat.hom_ext (elemPathRevMap_comp_self V R n)
    | Int.negSucc _ => Category.id_comp _)

@[simp, reassoc] theorem regularPathRevChainMap_comp_self (V : Type u) (R : Type v) [Ring R] :
    regularPathRevChainMap V R ≫ regularPathRevChainMap V R =
      𝟙 (regularPathChainComplex V R) := by
  refine HomologicalComplex.Hom.ext (funext fun
    | Int.ofNat n => ModuleCat.hom_ext (regularPathRevMap_comp_self V R n)
    | Int.negSucc _ => Category.id_comp _)

@[reassoc] theorem elemPathRevChainMap_naturality (R : Type v) [Ring R] {V W : Type u}
    (f : V → W) :
    elemPathRevChainMap V R ≫ elemPathChainMap R f =
      elemPathChainMap R f ≫ elemPathRevChainMap W R := by
  refine HomologicalComplex.Hom.ext (funext fun
    | Int.ofNat n => ModuleCat.hom_ext (elemPathMap_comp_elemPathRevMap R f n)
    | Int.negSucc _ => (Category.id_comp _).trans (Category.comp_id _).symm)

@[reassoc] theorem regularPathRevChainMap_naturality (R : Type v) [Ring R] {V W : Type u}
    (f : V → W) :
    regularPathRevChainMap V R ≫ regularPathChainMap R f =
      regularPathChainMap R f ≫ regularPathRevChainMap W R := by
  refine HomologicalComplex.Hom.ext (funext fun
    | Int.ofNat n => ?_ | Int.negSucc _ => (Category.id_comp _).trans (Category.comp_id _).symm)
  apply ModuleCat.hom_ext
  change (regularPathMap R f n).comp
      (pathRevSign n • Finsupp.lmapDomain R R (RegularElemPath.rev (V := V) (n := n))) =
    (pathRevSign n • Finsupp.lmapDomain R R (RegularElemPath.rev (V := W) (n := n))).comp
      (regularPathMap R f n)
  refine cancel_elemToRegularProj ?_
  rw [LinearMap.comp_assoc, ← elemToRegularProj_comp_elemPathRevMap, ← LinearMap.comp_assoc,
    ← elemToRegularProj_comp_elemPathMap, LinearMap.comp_assoc, elemPathMap_comp_elemPathRevMap,
    ← LinearMap.comp_assoc, elemToRegularProj_comp_elemPathRevMap, LinearMap.comp_assoc,
    elemToRegularProj_comp_elemPathMap, ← LinearMap.comp_assoc]

/-- Induced $\mathbb{Z}_2$ group action on `elemPathChainComplex V R`. -/
noncomputable def elemPathRevAction (V : Type u) (R : Type v) [Ring R] :
    Multiplicative (ZMod 2) →* CategoryTheory.End (elemPathChainComplex V R) where
  toFun g := if g.toAdd = 0 then 1 else CategoryTheory.End.of (elemPathRevChainMap V R)
  map_one' := by simp
  map_mul' g₁ g₂ := by
    rw [toAdd_mul]; by_cases h1 : g₁.toAdd = 0 <;> by_cases h2 : g₂.toAdd = 0
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · have h12 : g₁.toAdd + g₂.toAdd = 0 :=
        (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a + b = 0) _ _ h1 h2
      simp only [h1, h2, h12, ↓reduceIte]; ext : 1; exact (elemPathRevChainMap_comp_self V R).symm

/-- Induced $\mathbb{Z}_2$ group action on `regularPathChainComplex V R`. -/
noncomputable def regularPathRevAction (V : Type u) (R : Type v) [Ring R] :
    Multiplicative (ZMod 2) →* CategoryTheory.End (regularPathChainComplex V R) where
  toFun g := if g.toAdd = 0 then 1 else CategoryTheory.End.of (regularPathRevChainMap V R)
  map_one' := by simp
  map_mul' g₁ g₂ := by
    rw [toAdd_mul]; by_cases h1 : g₁.toAdd = 0 <;> by_cases h2 : g₂.toAdd = 0
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · have h12 : g₁.toAdd + g₂.toAdd = 0 :=
        (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a + b = 0) _ _ h1 h2
      simp only [h1, h2, h12, ↓reduceIte]; ext : 1
      exact (regularPathRevChainMap_comp_self V R).symm

@[simp] theorem regularPathRevAction_ofAdd_one_asHom (V : Type u) (R : Type v) [Ring R] :
    (regularPathRevAction V R (Multiplicative.ofAdd 1)).asHom = regularPathRevChainMap V R := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [regularPathRevAction, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, h1, ↓reduceIte]

@[reassoc] theorem regularPathRevAction_equivariant (R : Type v) [Ring R] {V W : Type u}
    (f : V → W) (g : Multiplicative (ZMod 2)) :
    (regularPathRevAction V R g).asHom ≫ regularPathChainMap R f =
      regularPathChainMap R f ≫ (regularPathRevAction W R g).asHom := by
  dsimp only [regularPathRevAction, MonoidHom.coe_mk, OneHom.coe_mk]; split_ifs
  · simp
  · exact regularPathRevChainMap_naturality R f

/-- Unsigned `R`-linear path reversal on regular `n`-chains. -/
noncomputable def unsignedRegularPathRev (V : Type u) (R : Type v) [Ring R] (n : ℕ) :
    (RegularElemPath V n →₀ R) →ₗ[R] (RegularElemPath V n →₀ R) :=
  Finsupp.lmapDomain R R RegularElemPath.rev

/-- Sharpness counterexample on `Fin 2` over `ℤ`: without `pathRevSign`, reversing `(0, 1)`
anti-commutes with `regularPathBoundary`. -/
theorem unsignedRegularPathRev_anticommutes_and_ne :
    let e01 : RegularElemPath (Fin 2) 1 :=
      ⟨id, fun j ↦ by rw [Fin.eq_zero j]; exact Fin.zero_ne_one⟩
    let c : RegularElemPath (Fin 2) 1 →₀ ℤ := Finsupp.single e01 1
    regularPathBoundary (Fin 2) ℤ 0 (unsignedRegularPathRev (Fin 2) ℤ 1 c) =
        -unsignedRegularPathRev (Fin 2) ℤ 0 (regularPathBoundary (Fin 2) ℤ 0 c) ∧
      regularPathBoundary (Fin 2) ℤ 0 (unsignedRegularPathRev (Fin 2) ℤ 1 c) ≠
        unsignedRegularPathRev (Fin 2) ℤ 0 (regularPathBoundary (Fin 2) ℤ 0 c) := by
  classical
  intro e01 c
  let v0 : RegularElemPath (Fin 2) 0 := ⟨fun _ ↦ 0, isRegularElemPath_zero _⟩
  let v1 : RegularElemPath (Fin 2) 0 := ⟨fun _ ↦ 1, isRegularElemPath_zero _⟩
  have hr0 : ∀ h, (⟨elemPathFace 0 e01.rev.val, h⟩ : RegularElemPath (Fin 2) 0) = v0 :=
    fun _ ↦ Subtype.ext (funext fun k ↦ by
      fin_cases k; dsimp [e01, v0, RegularElemPath.rev, elemPathRev, elemPathFace])
  have hr1 : ∀ h, (⟨elemPathFace 1 e01.rev.val, h⟩ : RegularElemPath (Fin 2) 0) = v1 :=
    fun _ ↦ Subtype.ext (funext fun k ↦ by
      fin_cases k; dsimp [e01, v1, RegularElemPath.rev, elemPathRev, elemPathFace]; decide)
  have hf0 : ∀ h, (⟨elemPathFace 0 e01.val, h⟩ : RegularElemPath (Fin 2) 0) = v1 :=
    fun _ ↦ Subtype.ext (funext fun k ↦ by fin_cases k; dsimp [e01, v1, elemPathFace])
  have hf1 : ∀ h, (⟨elemPathFace 1 e01.val, h⟩ : RegularElemPath (Fin 2) 0) = v0 :=
    fun _ ↦ Subtype.ext (funext fun k ↦ by fin_cases k; dsimp [e01, v0, elemPathFace]; decide)
  have hrev0 : unsignedRegularPathRev (Fin 2) ℤ 0 = LinearMap.id := by
    refine Finsupp.lhom_ext fun x r ↦ ?_
    have hx : x.rev = x := Subtype.ext (funext fun k ↦ by rw [Fin.eq_zero k]; rfl)
    simp [unsignedRegularPathRev, hx]
  have hlhs : regularPathBoundary (Fin 2) ℤ 0 (unsignedRegularPathRev (Fin 2) ℤ 1 c) =
      Finsupp.single v0 1 - Finsupp.single v1 1 := by
    dsimp only [c, unsignedRegularPathRev]
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, regularPathBoundary_single,
      Fin.sum_univ_two]
    simp only [isRegularElemPath_zero, ↓reduceDIte, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      one_smul, neg_one_smul, hr0, hr1, sub_eq_add_neg]
  have hrhs : unsignedRegularPathRev (Fin 2) ℤ 0 (regularPathBoundary (Fin 2) ℤ 0 c) =
      Finsupp.single v1 1 - Finsupp.single v0 1 := by
    rw [hrev0, LinearMap.id_apply]; dsimp only [c]
    rw [regularPathBoundary_single, Fin.sum_univ_two]
    simp only [isRegularElemPath_zero, ↓reduceDIte, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      one_smul, neg_one_smul, hf0, hf1, sub_eq_add_neg]
  refine ⟨by rw [hlhs, hrhs, neg_sub], fun heq ↦ ?_⟩
  have hv10 : v1 ≠ v0 := fun h ↦ Fin.zero_ne_one (congrFun (congrArg Subtype.val h) 0).symm
  have heval := DFunLike.congr_fun heq v0; rw [hlhs, hrhs] at heval
  simp only [FunLike.coe_sub, Pi.sub_apply, Finsupp.single_apply, hv10.symm, ↓reduceIte] at heval
  omega

end ReversalAction

/-! ### 5. Submodules Spanned by Regular Path Families & GLMY Path Homology -/

section SubmodulesAndGLMY

/-- Graded `R`-submodule of `regularPathChainComplex V R` supported on `P n`. -/
noncomputable def regularPathSubmoduleOfSet (R : Type v) [Ring R] {V : Type u}
    (P : ∀ n : ℕ, Set (ElemPath V n)) :
    ∀ q : ℤ, Submodule R ((regularPathChainComplex V R).X q)
  | Int.ofNat n => Finsupp.supported R R {x : RegularElemPath V n | x.val ∈ P n}
  | Int.negSucc _ => ⊥

@[grind =] theorem mem_regularPathSubmoduleOfSet_iff {R : Type v} [Ring R] {V : Type u}
    {P : ∀ n : ℕ, Set (ElemPath V n)} {n : ℕ} {c : RegularElemPath V n →₀ R} :
    c ∈ regularPathSubmoduleOfSet R P (n : ℤ) ↔
      ∀ x : RegularElemPath V n, x.val ∉ P n → c x = 0 := Finsupp.mem_supported' R c

@[simp] theorem single_mem_regularPathSubmoduleOfSet_iff {R : Type v} [Ring R] {V : Type u}
    {P : ∀ n : ℕ, Set (ElemPath V n)} {n : ℕ} {x : RegularElemPath V n} {r : R} :
    Finsupp.single x r ∈ regularPathSubmoduleOfSet R P (n : ℤ) ↔ r = 0 ∨ x.val ∈ P n := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hx : x.val ∈ P n
    · exact .inr hx
    · have h0 := mem_regularPathSubmoduleOfSet_iff.mp h x hx
      rw [Finsupp.single_eq_same] at h0; exact .inl h0
  · rintro (rfl | hx); exacts [by simp, Finsupp.single_mem_supported R r hx]

theorem regularPathSubmoduleOfSet_eq_span (R : Type v) [Ring R] {V : Type u}
    (P : ∀ n : ℕ, Set (ElemPath V n)) (n : ℕ) :
    regularPathSubmoduleOfSet R P (n : ℤ) =
      Submodule.span R
        ((fun x : RegularElemPath V n ↦ Finsupp.single x (1 : R)) '' {x | x.val ∈ P n}) :=
  Finsupp.supported_eq_span_single (R := R) _

/-- Free `R`-module linear equivalence `regularPathSubmoduleOfSet R P (n : ℤ) ≃ₗ[R] (P n →₀ R)`
when every path in `P n` is regular. -/
noncomputable def regularPathSubmoduleLinearEquiv (R : Type v) [Ring R] {V : Type u}
    (P : ∀ n : ℕ, Set (ElemPath V n))
    (hP : ∀ n {γ : ElemPath V n}, γ ∈ P n → IsRegularElemPath γ) (n : ℕ) :
    regularPathSubmoduleOfSet R P (n : ℤ) ≃ₗ[R] (P n →₀ R) :=
  (Finsupp.supportedEquivFinsupp {x : RegularElemPath V n | x.val ∈ P n}).trans
    (Finsupp.domLCongr
      { toFun := fun x ↦ ⟨x.val.val, x.property⟩, invFun :=
        fun y ↦ ⟨⟨y.val, hP n y.property⟩, y.property⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl })

@[simp] theorem regularPathSubmoduleLinearEquiv_apply (R : Type v) [Ring R] {V : Type u}
    (P : ∀ n : ℕ, Set (ElemPath V n))
    (hP : ∀ n {γ : ElemPath V n}, γ ∈ P n → IsRegularElemPath γ) (n : ℕ)
    (c : regularPathSubmoduleOfSet R P (n : ℤ)) (y : P n) :
    regularPathSubmoduleLinearEquiv R P hP n c y =
      DFunLike.coe (F := RegularElemPath V n →₀ R) c.val ⟨y.val, hP n y.property⟩ := rfl

theorem regularPathSubmoduleOfSet_mono {R : Type v} [Ring R] {V : Type u}
    {P P' : ∀ n : ℕ, Set (ElemPath V n)} (h : ∀ n, P n ⊆ P' n) (q : ℤ) :
    regularPathSubmoduleOfSet R P q ≤ regularPathSubmoduleOfSet R P' q := by
  cases q with
  | ofNat n => exact Finsupp.supported_mono (M := R) (R := R) fun x hx ↦ h n hx
  | negSucc _ => exact le_rfl

theorem map_regularPathSubmoduleOfSet_le_of_regular {R : Type v} [Ring R] {V W : Type u}
    {f : V → W} {P : ∀ n : ℕ, Set (ElemPath V n)} {Q : ∀ n : ℕ, Set (ElemPath W n)}
    (hf : ∀ n {γ : ElemPath V n},
      IsRegularElemPath γ → γ ∈ P n → IsRegularElemPath (f ∘ γ) → f ∘ γ ∈ Q n) (q : ℤ) :
    (regularPathSubmoduleOfSet R P q).map ((regularPathChainMap R f).f q).hom ≤
      regularPathSubmoduleOfSet R Q q := by
  cases q with
  | ofNat n =>
    classical
    rw [Int.ofNat_eq_natCast, regularPathSubmoduleOfSet_eq_span, Submodule.map_span_le]
    rintro _ ⟨x, hx, rfl⟩; rw [regularPathChainMap_f_nat_single]; split_ifs with hreg
    · exact Finsupp.single_mem_supported R 1 (hf n x.property hx hreg)
    · exact (regularPathSubmoduleOfSet R Q (n : ℤ)).zero_mem
  | negSucc _ => simp [regularPathSubmoduleOfSet]

theorem map_regularPathSubmoduleOfSet_le {R : Type v} [Ring R] {V W : Type u}
    {f : V → W} {P : ∀ n : ℕ, Set (ElemPath V n)} {Q : ∀ n : ℕ, Set (ElemPath W n)}
    (hf : ∀ n {γ : ElemPath V n},
      IsRegularElemPath γ → γ ∈ P n → IsRegularElemPath (f ∘ γ) ∧ f ∘ γ ∈ Q n) (q : ℤ) :
    (regularPathSubmoduleOfSet R P q).map ((regularPathChainMap R f).f q).hom ≤
      regularPathSubmoduleOfSet R Q q :=
  map_regularPathSubmoduleOfSet_le_of_regular (fun n _ hγ hmem _ ↦ (hf n hγ hmem).2) q

theorem injOn_regularPathChainMap_of_injOn {R : Type v} [Ring R] {V W : Type u}
    {f : V → W} {P : ∀ n : ℕ, Set (ElemPath V n)}
    (hinj : ∀ n, Set.InjOn (fun γ : ElemPath V n ↦ f ∘ γ) (P n))
    (hreg : ∀ n {γ : ElemPath V n}, IsRegularElemPath γ → γ ∈ P n → IsRegularElemPath (f ∘ γ))
    (q : ℤ) :
    Set.InjOn ((regularPathChainMap R f).f q) (regularPathSubmoduleOfSet R P q) := by
  intro c₁ hc₁ c₂ hc₂ heq
  suffices hzero : ∀ c ∈ regularPathSubmoduleOfSet R P q,
      ((regularPathChainMap R f).f q).hom c = 0 → c = 0 by
    refine sub_eq_zero.mp (hzero (c₁ - c₂) (Submodule.sub_mem _ hc₁ hc₂) ?_)
    rw [map_sub, sub_eq_zero]; exact heq
  intro c hc hmap; cases q with
  | ofNat n =>
    classical
    refine Finsupp.ext fun x ↦ ?_
    let c' : RegularElemPath V n →₀ R := c
    change c' x = 0
    by_cases hx : x.val ∈ P n
    · have hfx : IsRegularElemPath (f ∘ x.val) := hreg n x.property hx
      let y : RegularElemPath W n := ⟨f ∘ x.val, hfx⟩
      have hmap' : ((regularPathChainMap R f).f (n : ℤ)).hom c' = 0 := hmap
      have hy0 : (FunLike.evalLinearMap R (RegularElemPath W n →₀ R) y)
          (((regularPathChainMap R f).f (n : ℤ)).hom c') = 0 := by rw [hmap']; rfl
      conv_lhs at hy0 => rw [← c'.sum_single]
      rw [Finsupp.sum, map_sum, map_sum] at hy0
      have hterm : ∀ z ∈ c'.support,
          (FunLike.evalLinearMap R (RegularElemPath W n →₀ R) y)
            (((regularPathChainMap R f).f (n : ℤ)).hom (Finsupp.single z (c' z))) =
            if z = x then c' x else 0 := by
        intro z hz
        have hzP : z.val ∈ P n := by
          by_contra hnot
          exact (Finsupp.mem_support_iff.mp hz) (mem_regularPathSubmoduleOfSet_iff.mp hc z hnot)
        have hfz : IsRegularElemPath (f ∘ z.val) := hreg n z.property hzP
        rw [regularPathChainMap_f_nat_single]
        simp only [hfz, ↓reduceDIte, FunLike.evalLinearMap_apply, Finsupp.single_apply]
        by_cases hzx : z = x
        · subst hzx; simp [y]
        · have hne : (⟨f ∘ z.val, hfz⟩ : RegularElemPath W n) ≠ y := fun h ↦
            hzx (Subtype.ext (hinj n hzP hx (congrArg Subtype.val h)))
          simp [hne.symm, hzx]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hy0
      by_cases hxs : x ∈ c'.support
      · simpa [hxs] using hy0
      · exact Finsupp.notMem_support_iff.mp hxs
    · exact mem_regularPathSubmoduleOfSet_iff.mp hc x hx
  | negSucc _ => exact (Submodule.mem_bot R).mp hc

theorem map_regularPathRevAction_le {R : Type v} [Ring R] {V : Type u}
    {P : ∀ n : ℕ, Set (ElemPath V n)}
    (hP : ∀ n {γ : ElemPath V n}, γ ∈ P n → elemPathRev γ ∈ P n)
    (g : Multiplicative (ZMod 2)) (q : ℤ) :
    (regularPathSubmoduleOfSet R P q).map ((regularPathRevAction V R g).asHom.f q).hom ≤
      regularPathSubmoduleOfSet R P q := by
  dsimp only [regularPathRevAction, MonoidHom.coe_mk, OneHom.coe_mk]; split_ifs
  · simp
  · cases q with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast]; conv_lhs => rw [regularPathSubmoduleOfSet_eq_span]
      rw [Submodule.map_span_le]; rintro _ ⟨x, hx, rfl⟩
      change ((regularPathRevChainMap V R).f (n : ℤ)).hom (Finsupp.single x 1) ∈ _
      rw [regularPathRevChainMap_f_nat_single]
      exact zsmul_mem (single_mem_regularPathSubmoduleOfSet_iff.mpr (.inr (hP n hx))) _
    | negSucc _ => simp [regularPathSubmoduleOfSet]

/-- Graded `R`-submodule $\mathcal{A}_\bullet(D; R)$ spanned by allowed regular paths of `D`. -/
noncomputable def allowedRegularPathSubmodule {V : Type u} (D : Digraph V) (R : Type v)
    [Ring R] : ∀ q : ℤ, Submodule R ((regularPathChainComplex V R).X q) :=
  regularPathSubmoduleOfSet R fun n ↦ {γ : ElemPath V n | IsAllowedRegularPath D γ}

lemma allowedRegularPathSubmodule_def {V : Type u} (D : Digraph V) (R : Type v) [Ring R] :
    allowedRegularPathSubmodule D R =
      regularPathSubmoduleOfSet R (fun n ↦ {γ : ElemPath V n | IsAllowedRegularPath D γ}) := rfl

@[grind =] theorem mem_allowedRegularPathSubmodule_iff {V : Type u} {D : Digraph V}
    {R : Type v} [Ring R] {n : ℕ} {c : RegularElemPath V n →₀ R} :
    c ∈ allowedRegularPathSubmodule D R (n : ℤ) ↔
      ∀ x : RegularElemPath V n, ¬ IsAllowedRegularPath D x.val → c x = 0 :=
  mem_regularPathSubmoduleOfSet_iff

/-- Free `R`-module linear equivalence on `allowedRegularPathSubmodule D R (n : ℤ)`. -/
noncomputable def allowedRegularPathSubmoduleLinearEquiv {V : Type u} (D : Digraph V)
    (R : Type v) [Ring R] (n : ℕ) :
    allowedRegularPathSubmodule D R (n : ℤ) ≃ₗ[R]
      ({γ : ElemPath V n | IsAllowedRegularPath D γ} →₀ R) :=
  regularPathSubmoduleLinearEquiv R (fun m ↦ {γ : ElemPath V m | IsAllowedRegularPath D γ})
    (fun _ _ h ↦ h.1) n

@[simp] theorem allowedRegularPathSubmodule_loopless {V : Type u} (D : Digraph V)
    (R : Type v) [Ring R] :
    allowedRegularPathSubmodule D.loopless R = allowedRegularPathSubmodule D R := by
  simp only [allowedRegularPathSubmodule_def, isAllowedRegularPath_loopless_iff]

theorem allowedRegularPathSubmodule_mono {V : Type u} {R : Type v} [Ring R] {D₁ D₂ : Digraph V}
    (h : D₁ ≤ D₂) (q : ℤ) :
    allowedRegularPathSubmodule D₁ R q ≤ allowedRegularPathSubmodule D₂ R q := by
  rw [allowedRegularPathSubmodule_def, allowedRegularPathSubmodule_def]
  apply regularPathSubmoduleOfSet_mono
  intro _ _ hγ; exact ⟨hγ.1, fun j ↦ h (hγ.2 j)⟩

/-- The GLMY $\partial$-invariant chain complex $\Omega_\bullet(D; R)$. -/
@[implicit_reducible] noncomputable def omegaChainComplex {V : Type u} (D : Digraph V)
    (R : Type v) [Ring R] : ChainComplex (ModuleCat.{max u v} R) ℤ :=
  ChainComplex.infComplex (regularPathChainComplex V R) (allowedRegularPathSubmodule D R)

/-- Degree-`q` GLMY path homology $H_q(D; R)$ of `D` over `R`. -/
@[implicit_reducible] noncomputable def PathHomology {V : Type u} (D : Digraph V) (R : Type v)
    [Ring R] (q : ℤ) : ModuleCat.{max u v} R :=
  ChainComplex.embeddedHomology (regularPathChainComplex V R) (allowedRegularPathSubmodule D R) q

lemma pathHomology_def {V : Type u} (D : Digraph V) (R : Type v) [Ring R] (q : ℤ) :
    PathHomology D R q =
      ChainComplex.embeddedHomology (regularPathChainComplex V R)
        (allowedRegularPathSubmodule D R) q := rfl

theorem map_allowedRegularPathSubmodule_le {R : Type v} [Ring R] {V W : Type u} {D : Digraph V}
    {D' : Digraph W} {f : V → W}
    (hf : ∀ ⦃u v : V⦄, D.Adj u v → D'.Adj (f u) (f v) ∨ f u = f v) (q : ℤ) :
    (allowedRegularPathSubmodule D R q).map ((regularPathChainMap R f).f q).hom ≤
      allowedRegularPathSubmodule D' R q := by
  rw [allowedRegularPathSubmodule_def, allowedRegularPathSubmodule_def]
  apply map_regularPathSubmoduleOfSet_le_of_regular
  intro _ _ _ hadj hreg; exact ⟨hreg, fun j ↦ (hf (hadj.2 j)).resolve_right (hreg j)⟩

/-- Induced chain map `omegaChainComplex D R ⟶ omegaChainComplex D' R` for a reflexive map `f`. -/
noncomputable def omegaChainMap (R : Type v) [Ring R] {V W : Type u} {D : Digraph V}
    {D' : Digraph W} (f : V → W)
    (hf : ∀ ⦃u v : V⦄, D.Adj u v → D'.Adj (f u) (f v) ∨ f u = f v) :
    omegaChainComplex D R ⟶ omegaChainComplex D' R :=
  ChainComplex.infMap (regularPathChainMap R f) (map_allowedRegularPathSubmodule_le hf)

@[simp] theorem omegaChainMap_id {V : Type u} (D : Digraph V) (R : Type v) [Ring R]
    (hid : ∀ ⦃u v : V⦄, D.Adj u v → D.Adj u v ∨ u = v) :
    omegaChainMap R (D := D) (D' := D) id hid = 𝟙 (omegaChainComplex D R) := by
  dsimp only [omegaChainMap, omegaChainComplex]
  rw [ChainComplex.infMap_congr (regularPathChainMap_id V R) _ (fun _ ↦ by simp),
    ChainComplex.infMap_id]

theorem omegaChainMap_comp (R : Type v) [Ring R] {U V W : Type u} {D : Digraph U}
    {D' : Digraph V} {D'' : Digraph W} (f : U → V) (g : V → W)
    (hf : ∀ ⦃u v : U⦄, D.Adj u v → D'.Adj (f u) (f v) ∨ f u = f v)
    (hg : ∀ ⦃u v : V⦄, D'.Adj u v → D''.Adj (g u) (g v) ∨ g u = g v)
    (hgf : ∀ ⦃u v : U⦄, D.Adj u v → D''.Adj (g (f u)) (g (f v)) ∨ g (f u) = g (f v)) :
    omegaChainMap R (g ∘ f) hgf = omegaChainMap R f hf ≫ omegaChainMap R g hg := by
  dsimp only [omegaChainMap]
  rw [ChainComplex.infMap_congr (regularPathChainMap_comp R f g) _
    (fun q ↦ by
      rintro _ ⟨x, hx, rfl⟩
      exact map_allowedRegularPathSubmodule_le hg q
        (Submodule.mem_map_of_mem
          (map_allowedRegularPathSubmodule_le hf q (Submodule.mem_map_of_mem hx)))),
    ChainComplex.infMap_comp (regularPathChainMap R f) (regularPathChainMap R g)
      (map_allowedRegularPathSubmodule_le hf) (map_allowedRegularPathSubmodule_le hg)]

/-- Induced morphism `PathHomology D R q ⟶ PathHomology D' R q` for a reflexive map `f`. -/
noncomputable def pathHomologyMap (R : Type v) [Ring R] {V W : Type u} {D : Digraph V}
    {D' : Digraph W} (f : V → W)
    (hf : ∀ ⦃u v : V⦄, D.Adj u v → D'.Adj (f u) (f v) ∨ f u = f v) (q : ℤ) :
    PathHomology D R q ⟶ PathHomology D' R q :=
  ChainComplex.embeddedHomologyMap (regularPathChainMap R f)
    (map_allowedRegularPathSubmodule_le hf) q

@[simp] theorem pathHomologyMap_id {V : Type u} (D : Digraph V) (R : Type v) [Ring R] (q : ℤ)
    (hid : ∀ ⦃u v : V⦄, D.Adj u v → D.Adj u v ∨ u = v) :
    pathHomologyMap R (D := D) (D' := D) id hid q = 𝟙 (PathHomology D R q) := by
  dsimp only [pathHomologyMap, PathHomology]
  rw [ChainComplex.embeddedHomologyMap_congr (regularPathChainMap_id V R) _
    (fun _ ↦ by simp) q, ChainComplex.embeddedHomologyMap_id]

theorem pathHomologyMap_comp (R : Type v) [Ring R] {U V W : Type u} {D : Digraph U}
    {D' : Digraph V} {D'' : Digraph W} (f : U → V) (g : V → W)
    (hf : ∀ ⦃u v : U⦄, D.Adj u v → D'.Adj (f u) (f v) ∨ f u = f v)
    (hg : ∀ ⦃u v : V⦄, D'.Adj u v → D''.Adj (g u) (g v) ∨ g u = g v) (q : ℤ)
    (hgf : ∀ ⦃u v : U⦄, D.Adj u v → D''.Adj (g (f u)) (g (f v)) ∨ g (f u) = g (f v)) :
    pathHomologyMap R (g ∘ f) hgf q =
      pathHomologyMap R f hf q ≫ pathHomologyMap R g hg q := by
  dsimp only [pathHomologyMap]
  rw [ChainComplex.embeddedHomologyMap_congr (regularPathChainMap_comp R f g) _
    (fun r ↦ by
      rintro _ ⟨x, hx, rfl⟩
      exact map_allowedRegularPathSubmodule_le hg r
        (Submodule.mem_map_of_mem
          (map_allowedRegularPathSubmodule_le hf r (Submodule.mem_map_of_mem hx)))) q,
    ChainComplex.embeddedHomologyMap_comp (regularPathChainMap R f) (regularPathChainMap R g)
      (map_allowedRegularPathSubmodule_le hf) (map_allowedRegularPathSubmodule_le hg)]

/-- Induced $\mathbb{Z}_2$ path-reversal action on `omegaChainComplex D R` when `D` is symmetric. -/
noncomputable def omegaRevAction {V : Type u} {D : Digraph V} (hD : D.IsSymmetric)
    (R : Type v) [Ring R] :
    Multiplicative (ZMod 2) →* CategoryTheory.End (omegaChainComplex D R) :=
  ChainComplex.infAction (regularPathRevAction V R)
    (map_regularPathRevAction_le fun _ _ ↦ hD.isAllowedRegularPath_elemPathRev)

/-- Induced $\mathbb{Z}_2$ path-reversal action on `PathHomology D R q` when `D` is symmetric. -/
noncomputable def pathHomologyRevAction {V : Type u} {D : Digraph V} (hD : D.IsSymmetric)
    (R : Type v) [Ring R] (q : ℤ) :
    Multiplicative (ZMod 2) →* CategoryTheory.End (PathHomology D R q) :=
  ChainComplex.embeddedHomologyAction (regularPathRevAction V R)
    (map_regularPathRevAction_le fun _ _ ↦ hD.isAllowedRegularPath_elemPathRev) q

/-- Single-arc witness on `Fin 2` (`0 → 1`) showing `allowedRegularPathSubmodule` is not
invariant under `regularPathRevChainMap` when `D` is not symmetric. -/
theorem not_reversal_invariant_allowedRegularPathSubmodule_fin_two :
    let D : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
    ¬ ((allowedRegularPathSubmodule D ℤ (1 : ℕ)).map
        ((regularPathRevChainMap (Fin 2) ℤ).f (1 : ℕ)).hom ≤
      allowedRegularPathSubmodule D ℤ (1 : ℕ)) := by
  intro D hle
  let e01 : RegularElemPath (Fin 2) 1 := ⟨id, fun j ↦ by rw [Fin.eq_zero j]; exact Fin.zero_ne_one⟩
  have he01 : IsAllowedRegularPath D e01.val :=
    ⟨e01.property, fun j ↦ by rw [Fin.eq_zero j]; exact ⟨rfl, rfl⟩⟩
  have h1 : (Finsupp.single e01 (1 : ℤ) : (regularPathChainComplex (Fin 2) ℤ).X (1 : ℕ)) ∈
      allowedRegularPathSubmodule D ℤ (1 : ℕ) := Finsupp.single_mem_supported ℤ (1 : ℤ) he01
  have hmem := hle (Submodule.mem_map_of_mem h1)
  rw [regularPathRevChainMap_f_nat_single] at hmem
  have hnot : ¬ IsAllowedRegularPath D e01.rev.val := fun h ↦ Fin.zero_ne_one (h.2 0).1.symm
  have h0 := mem_allowedRegularPathSubmodule_iff.mp hmem e01.rev hnot
  simp [pathRevSign] at h0

/-- Directed `2`-path witness on `Fin 3` (`0 → 1 → 2`) showing `allowedRegularPathSubmodule` need
not be a subchain of `regularPathChainComplex`. -/
theorem not_isSubchain_allowedRegularPathSubmodule_fin_three :
    let D : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩
    ¬ ChainComplex.IsSubchain (regularPathChainComplex (Fin 3) ℤ)
        (allowedRegularPathSubmodule D ℤ) := by
  classical
  intro D hsub
  let γ012 : RegularElemPath (Fin 3) 2 := ⟨id, fun j ↦ by fin_cases j <;> decide⟩
  have h012 : IsAllowedRegularPath D γ012.val := ⟨γ012.property, fun j ↦ by fin_cases j <;> decide⟩
  have hmem : (Finsupp.single γ012 (1 : ℤ) : (regularPathChainComplex (Fin 3) ℤ).X ((2 : ℕ) : ℤ)) ∈
      allowedRegularPathSubmodule D ℤ ((2 : ℕ) : ℤ) := Finsupp.single_mem_supported ℤ (1 : ℤ) h012
  have hd := hsub.d_mem hmem
  change ((regularPathChainComplex (Fin 3) ℤ).d (((1 : ℕ) : ℤ) + 1) ((1 : ℕ) : ℤ)).hom
      (Finsupp.single γ012 (1 : ℤ)) ∈ allowedRegularPathSubmodule D ℤ ((1 : ℕ) : ℤ) at hd
  rw [regularPathChainComplex_d_nat] at hd
  change regularPathBoundary (Fin 3) ℤ 1 (Finsupp.single γ012 (1 : ℤ)) ∈
    allowedRegularPathSubmodule D ℤ ((1 : ℕ) : ℤ) at hd
  have hreg0 : IsRegularElemPath (elemPathFace 0 γ012.val) := fun j ↦ by fin_cases j; decide
  have hreg1 : IsRegularElemPath (elemPathFace 1 γ012.val) := fun j ↦ by fin_cases j; decide
  have hreg2 : IsRegularElemPath (elemPathFace 2 γ012.val) := fun j ↦ by fin_cases j; decide
  let f02 : RegularElemPath (Fin 3) 1 := ⟨elemPathFace 1 γ012.val, hreg1⟩
  have hnot02 : ¬ IsAllowedRegularPath D f02.val := fun h ↦ by
    have hadj := h.2 0
    change ((0 : Fin 3) = 0 ∧ (2 : Fin 3) = 1) ∨ ((0 : Fin 3) = 1 ∧ (2 : Fin 3) = 2) at hadj
    omega
  have h0 := mem_allowedRegularPathSubmodule_iff.mp hd f02 hnot02
  rw [regularPathBoundary_single, Fin.sum_univ_three] at h0
  simp only [hreg0, hreg1, hreg2, ↓reduceDIte] at h0
  have hne0 : (⟨elemPathFace 0 γ012.val, hreg0⟩ : RegularElemPath (Fin 3) 1) ≠ f02 := fun h ↦ by
    have hv : elemPathFace 0 (id : ElemPath (Fin 3) 2) 0 =
        elemPathFace 1 (id : ElemPath (Fin 3) 2) 0 := congrFun (congrArg Subtype.val h) 0
    dsimp [elemPathFace] at hv; exact absurd hv (by decide)
  have hne2 : (⟨elemPathFace 2 γ012.val, hreg2⟩ : RegularElemPath (Fin 3) 1) ≠ f02 := fun h ↦ by
    have hv : elemPathFace 2 (id : ElemPath (Fin 3) 2) 1 =
        elemPathFace 1 (id : ElemPath (Fin 3) 2) 1 := congrFun (congrArg Subtype.val h) 1
    dsimp [elemPathFace] at hv; exact absurd hv (by decide)
  have hp2 : (-1 : ℤ) ^ (2 : ℕ) = 1 := rfl
  dsimp only [f02] at h0 hne0 hne2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, hp2, one_smul,
    neg_one_smul, FunLike.coe_add, FunLike.coe_neg, Pi.add_apply, Pi.neg_apply,
    Finsupp.single_apply, hne0.symm, hne2.symm, ↓reduceIte] at h0
  omega

end SubmodulesAndGLMY

end Digraph
