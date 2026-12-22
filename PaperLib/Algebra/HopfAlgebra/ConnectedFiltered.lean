module

public import PaperLib.Algebra.HopfAlgebra.Antipode

/-!
# Connected Filtered Bialgebras and Recursive Takeuchi Antipodes

This module develops the general theory of connected `ℕ`-filtered bialgebras over arbitrary
commutative rings `R`, the Sweedler--Takeuchi reduced coproduct degree-drop lemma on the
augmentation filtration `F_n^+ = F_n ⊓ ker ε`, automatic Takeuchi conilpotency and canonical
`HopfAlgebra` structure (`hopfAlgebraOfConnectedFiltration`), recursive antipode formulas in terms
of `(Φ ⊗ Φ)(Δ(x))` and explicit `Finset` pure-tensor decompositions, functorial intertwining by
bialgebra homomorphisms, and non-vacuity and hypothesis-sharpness witnesses on `ℤ[X]` and
`Bialgebra.ProdCounit ℤ ℤ`.

## Main declarations

- `Bialgebra.IsConnectedFiltration`, `Bialgebra.IsConnectedFiltration.ofComulLe`: connected
  `ℕ`-filtrations on `R`-bialgebras and equivalence between antidiagonal (`p + q = n`) and
  subdiagonal (`p + q ≤ n`) comultiplication conditions.
- `Bialgebra.IsConnectedGraded.isConnectedFiltration`: canonical connected filtration
  `n ↦ ∑ i ∈ Finset.range (n + 1), ℬ i` induced by a connected `ℕ`-grading `ℬ`.
- `BialgHom.IsFiltered`: filtered `R`-bialgebra homomorphisms with identity and composition closure.
- `Bialgebra.augFiltration`: augmentation filtration `F_n^+ = F n ⊓ ker ε`, with
  `augFiltration_zero_eq_bot`, augmentation splitting, and the Sweedler--Takeuchi degree-drop
  theorem `map_augEnd_comul_mem_augFiltration` and reduced coproduct identity
  `comul_eq_tmul_one_add_one_tmul_add_map_augEnd`.
- `Bialgebra.augEndConvPow_eq_zero_of_mem_filtration`,
  `Bialgebra.IsConnectedFiltration.isTakeuchiConilpotent`,
  `Bialgebra.hopfAlgebraOfConnectedFiltration`: Takeuchi conilpotency and unique `HopfAlgebra`
  structure on any connected filtered `R`-bialgebra.
- `HopfAlgebra.antipode_eq_neg_sub_mul_antipode_augEnd_comul`,
  `HopfAlgebra.antipode_eq_neg_sub_mul_augEnd_antipode_comul`,
  `HopfAlgebra.antipode_eq_neg_sub_sum_antipode_mul_of_comul_sub`,
  `HopfAlgebra.antipode_eq_neg_sub_sum_mul_antipode_of_comul_sub`: left and right recursive
  antipode formulas on `ker ε`.
- `Bialgebra.polynomial_int_connectedFiltration_antipode_witness`,
  `Bialgebra.prodCounit_int_not_isConnectedFiltration_top`: non-vacuity and sharpness witnesses.
-/

@[expose] public section

open scoped TensorProduct
open WithConv

namespace BialgHom

section Filtered

variable {R A B C : Type*} [CommRing R] [Ring A] [Bialgebra R A] [Ring B] [Bialgebra R B]
  [Ring C] [Bialgebra R C]

/-- An `R`-bialgebra homomorphism `f : A →ₐc[R] B` is filtered with respect to `ℕ`-indexed
submodule families `F_A` and `F_B` if `f(F_A n) ⊆ F_B n` for every `n : ℕ`. -/
def IsFiltered (F_A : ℕ → Submodule R A) (F_B : ℕ → Submodule R B) (f : A →ₐc[R] B) : Prop :=
  ∀ n : ℕ, ∀ x ∈ F_A n, f x ∈ F_B n

/-- Definitional unfolding of `BialgHom.IsFiltered`. -/
theorem isFiltered_def (F_A : ℕ → Submodule R A) (F_B : ℕ → Submodule R B) (f : A →ₐc[R] B) :
    f.IsFiltered F_A F_B = ∀ n : ℕ, ∀ x ∈ F_A n, f x ∈ F_B n := rfl

/-- Pointwise characterization of `BialgHom.IsFiltered`. -/
@[simp, grind =]
theorem isFiltered_iff {F_A : ℕ → Submodule R A} {F_B : ℕ → Submodule R B} {f : A →ₐc[R] B} :
    f.IsFiltered F_A F_B ↔ ∀ n : ℕ, ∀ x ∈ F_A n, f x ∈ F_B n := Iff.rfl

/-- Submodule-map formulation of `BialgHom.IsFiltered`. -/
theorem isFiltered_iff_map_le {F_A : ℕ → Submodule R A} {F_B : ℕ → Submodule R B}
    {f : A →ₐc[R] B} :
    f.IsFiltered F_A F_B ↔ ∀ n : ℕ, Submodule.map f.toLinearMap (F_A n) ≤ F_B n :=
  forall_congr' fun _ ↦ Submodule.map_le_iff_le_comap.symm

/-- The identity `R`-bialgebra homomorphism is filtered for any `ℕ`-filtration `F`. -/
theorem IsFiltered.id (F : ℕ → Submodule R A) : (BialgHom.id R A).IsFiltered F F :=
  fun _ _ hx ↦ hx

/-- Composition of filtered `R`-bialgebra homomorphisms is filtered. -/
theorem IsFiltered.comp {F_A : ℕ → Submodule R A} {F_B : ℕ → Submodule R B}
    {F_C : ℕ → Submodule R C} {g : B →ₐc[R] C} {f : A →ₐc[R] B}
    (hg : g.IsFiltered F_B F_C) (hf : f.IsFiltered F_A F_B) :
    (g.comp f).IsFiltered F_A F_C :=
  fun n x hx ↦ hg n (f x) (hf n x hx)

end Filtered

end BialgHom

namespace Bialgebra

section ConnectedFiltration

variable {R B : Type*} [CommRing R] [Ring B] [Bialgebra R B]

private lemma sum_submodule_le_iff {ι : Type*} {M : Type*} [AddCommMonoid M] [Module R M]
    {s : Finset ι} {f : ι → Submodule R M} {N : Submodule R M} :
    ∑ i ∈ s, f i ≤ N ↔ ∀ i ∈ s, f i ≤ N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Submodule.add_eq_sup, sup_le_iff, ih, Finset.forall_mem_insert]

private lemma le_sum_submodule_of_mem {ι : Type*} {M : Type*} [AddCommMonoid M] [Module R M]
    (s : Finset ι) (f : ι → Submodule R M) {i : ι} (hi : i ∈ s) :
    f i ≤ ∑ j ∈ s, f j :=
  Finset.single_le_sum (f := f) (fun _ _ ↦ bot_le) hi

private lemma range_map_subtype_mono {F₁ G₁ F₂ G₂ : Submodule R B} (h₁ : F₁ ≤ F₂) (h₂ : G₁ ≤ G₂) :
    LinearMap.range (_root_.TensorProduct.map F₁.subtype G₁.subtype) ≤
      LinearMap.range (_root_.TensorProduct.map F₂.subtype G₂.subtype) := by
  rintro _ ⟨t, rfl⟩
  exact ⟨_root_.TensorProduct.map (Submodule.inclusion h₁) (Submodule.inclusion h₂) t, by
    induction t using _root_.TensorProduct.inductionOn with
    | tmul u v => rfl
    | add x y hx hy => simp [map_add, hx, hy]⟩

variable (R) in
/-- A connected `ℕ`-filtration on a ring `R`-bialgebra `B` is an ascending exhaustive family of
`R`-submodules `F : ℕ → Submodule R B` with `F 0 = range (algebraMap R B)` that is compatible with
multiplication and comultiplication. -/
class IsConnectedFiltration (F : ℕ → Submodule R B) : Prop where
  /-- The filtration is ascending (`m ≤ n → F m ≤ F n`). -/
  mono : Monotone F
  /-- Every element of `B` lies in some filtration stage `F n`. -/
  exhaustive : ∀ x : B, ∃ n : ℕ, x ∈ F n
  /-- Degree-zero elements lie in the scalar image `range (Algebra.linearMap R B)`. -/
  zero_le_range : F 0 ≤ LinearMap.range (Algebra.linearMap R B)
  /-- The multiplicative identity `1 : B` lies in `F 0`. -/
  one_mem_zero : (1 : B) ∈ F 0
  /-- Multiplication respects filtration degrees (`F p * F q ⊆ F (p + q)`). -/
  mul_mem : ∀ ⦃p q : ℕ⦄ ⦃x y : B⦄, x ∈ F p → y ∈ F q → x * y ∈ F (p + q)
  /-- Comultiplication maps `F n` into the antidiagonal tensor sum `∑_{p + q = n} im(F p ⊗ F q)`. -/
  comul_mem : ∀ ⦃n : ℕ⦄ ⦃x : B⦄, x ∈ F n →
    Coalgebra.comul (R := R) x ∈
      ∑ pq ∈ Finset.antidiagonal n,
        LinearMap.range (_root_.TensorProduct.map (F pq.1).subtype (F pq.2).subtype)

/-- Six-axiom characterization of `Bialgebra.IsConnectedFiltration`. -/
@[grind =]
theorem isConnectedFiltration_iff (F : ℕ → Submodule R B) :
    IsConnectedFiltration R F ↔
      Monotone F ∧
      (∀ x : B, ∃ n : ℕ, x ∈ F n) ∧
      F 0 ≤ LinearMap.range (Algebra.linearMap R B) ∧
      (1 : B) ∈ F 0 ∧
      (∀ ⦃p q : ℕ⦄ ⦃x y : B⦄, x ∈ F p → y ∈ F q → x * y ∈ F (p + q)) ∧
      (∀ ⦃n : ℕ⦄ ⦃x : B⦄, x ∈ F n →
        Coalgebra.comul (R := R) x ∈
          ∑ pq ∈ Finset.antidiagonal n,
            LinearMap.range (_root_.TensorProduct.map (F pq.1).subtype (F pq.2).subtype)) :=
  ⟨fun h ↦ ⟨h.mono, h.exhaustive, h.zero_le_range, h.one_mem_zero, h.mul_mem, h.comul_mem⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- In a connected filtered `R`-bialgebra, the supremum of all filtration stages is `⊤`. -/
theorem IsConnectedFiltration.iSup_eq_top (F : ℕ → Submodule R B) [IsConnectedFiltration R F] :
    ⨆ n : ℕ, F n = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨n, hn⟩ := IsConnectedFiltration.exhaustive (R := R) (F := F) x
  exact Submodule.mem_iSup_of_mem n hn

/-- Every scalar `algebraMap R B r` belongs to `F n` in a connected filtered `R`-bialgebra. -/
theorem IsConnectedFiltration.algebraMap_mem (F : ℕ → Submodule R B) [IsConnectedFiltration R F]
    (r : R) (n : ℕ) : algebraMap R B r ∈ F n := by
  refine IsConnectedFiltration.mono (R := R) (Nat.zero_le n) ?_
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem (F 0) r (IsConnectedFiltration.one_mem_zero (R := R))

/-- In a connected filtered `R`-bialgebra, `1 ∈ F n` for every `n : ℕ`. -/
theorem IsConnectedFiltration.one_mem (F : ℕ → Submodule R B) [IsConnectedFiltration R F]
    (n : ℕ) : (1 : B) ∈ F n :=
  IsConnectedFiltration.mono (R := R) (Nat.zero_le n) (IsConnectedFiltration.one_mem_zero (R := R))

/-- In a connected filtered `R`-bialgebra, `F 0 = range (Algebra.linearMap R B)`. -/
theorem IsConnectedFiltration.zero_eq_range (F : ℕ → Submodule R B) [IsConnectedFiltration R F] :
    F 0 = LinearMap.range (Algebra.linearMap R B) := by
  refine le_antisymm (IsConnectedFiltration.zero_le_range (R := R)) ?_
  rintro _ ⟨r, rfl⟩
  exact IsConnectedFiltration.algebraMap_mem F r 0

/-- For any monotone sequence of submodules `F : ℕ → Submodule R B`, the antidiagonal tensor sum
`∑_{p + q = n} im(F p ⊗ F q)` equals the subdiagonal tensor sum `∑_{p + q ≤ n} im(F p ⊗ F q)`. -/
theorem sum_antidiagonal_range_map_subtype_eq_sum_filter_le {F : ℕ → Submodule R B}
    (hmono : Monotone F) (n : ℕ) :
    (∑ pq ∈ Finset.antidiagonal n,
        LinearMap.range (_root_.TensorProduct.map (F pq.1).subtype (F pq.2).subtype)) =
      ∑ pq ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun pq ↦ pq.1 + pq.2 ≤ n),
        LinearMap.range (_root_.TensorProduct.map (F pq.1).subtype (F pq.2).subtype) := by
  let g : ℕ × ℕ → Submodule R (B ⊗[R] B) := fun pq ↦
    LinearMap.range (_root_.TensorProduct.map (F pq.1).subtype (F pq.2).subtype)
  refine le_antisymm (sum_submodule_le_iff.mpr fun pq hpq ↦ ?_)
    (sum_submodule_le_iff.mpr fun pq hpq ↦ ?_)
  · rw [Finset.mem_antidiagonal] at hpq
    refine le_sum_submodule_of_mem _ g ?_
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    omega
  · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpq
    refine (range_map_subtype_mono (hmono (show pq.1 ≤ n - pq.2 by omega)) le_rfl).trans ?_
    refine le_sum_submodule_of_mem (Finset.antidiagonal n) g (i := (n - pq.2, pq.2)) ?_
    rw [Finset.mem_antidiagonal]
    omega

/-- Equivalence between the antidiagonal (`p + q = n`) and subdiagonal (`p + q ≤ n`) coproduct
membership conditions for any monotone submodule sequence `F : ℕ → Submodule R B`. -/
theorem IsConnectedFiltration.comul_mem_iff_le {F : ℕ → Submodule R B} (hmono : Monotone F)
    (n : ℕ) (x : B) :
    (Coalgebra.comul (R := R) x ∈
      ∑ pq ∈ Finset.antidiagonal n,
        LinearMap.range (_root_.TensorProduct.map (F pq.1).subtype (F pq.2).subtype)) ↔
    (Coalgebra.comul (R := R) x ∈
      ∑ pq ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun pq ↦ pq.1 + pq.2 ≤ n),
        LinearMap.range (_root_.TensorProduct.map (F pq.1).subtype (F pq.2).subtype)) := by
  rw [sum_antidiagonal_range_map_subtype_eq_sum_filter_le hmono n]

/-- Constructor for `Bialgebra.IsConnectedFiltration` from step-one monotonicity
`∀ n, F n ≤ F (n + 1)` and the subdiagonal coproduct condition `p + q ≤ n`. -/
theorem IsConnectedFiltration.ofComulLe {F : ℕ → Submodule R B}
    (hstep : ∀ n : ℕ, F n ≤ F (n + 1))
    (hexh : ∀ x : B, ∃ n : ℕ, x ∈ F n)
    (hzero : F 0 ≤ LinearMap.range (Algebra.linearMap R B))
    (hone : (1 : B) ∈ F 0)
    (hmul : ∀ ⦃p q : ℕ⦄ ⦃x y : B⦄, x ∈ F p → y ∈ F q → x * y ∈ F (p + q))
    (hcomul : ∀ ⦃n : ℕ⦄ ⦃x : B⦄, x ∈ F n →
      Coalgebra.comul (R := R) x ∈
        ∑ pq ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun pq ↦ pq.1 + pq.2 ≤ n),
          LinearMap.range (_root_.TensorProduct.map (F pq.1).subtype (F pq.2).subtype)) :
    IsConnectedFiltration R F := by
  have hmono : Monotone F := monotone_nat_of_le_succ hstep
  refine ⟨hmono, hexh, hzero, hone, hmul, fun {n x} hx ↦ ?_⟩
  rw [comul_mem_iff_le hmono]
  exact hcomul hx

/-- Every connected `ℕ`-graded `R`-bialgebra `ℬ : ℕ → Submodule R B` induces a canonical connected
`ℕ`-filtration `fun n ↦ ∑ i ∈ Finset.range (n + 1), ℬ i` by cumulative degree submodules. -/
theorem IsConnectedGraded.isConnectedFiltration (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ]
    [IsConnectedGraded R ℬ] :
    IsConnectedFiltration R (fun n ↦ ∑ i ∈ Finset.range (n + 1), ℬ i) := by
  let F : ℕ → Submodule R B := fun n ↦ ∑ i ∈ Finset.range (n + 1), ℬ i
  refine IsConnectedFiltration.ofComulLe (F := F)
    (fun n ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _))
      (fun _ _ _ ↦ bot_le))
    (fun x ↦ ?_)
    (by simp [F, IsConnectedGraded.grade_zero_le_range (R := R) (ℬ := ℬ)])
    (by
      change (1 : B) ∈ ∑ i ∈ Finset.range 1, ℬ i
      rw [Finset.range_one, Finset.sum_singleton]
      exact SetLike.GradedOne.one_mem)
    (fun {p q x y} hx hy ↦ ?_)
    (fun {n x} hx ↦ ?_)
  · classical
    let N : ℕ := (DirectSum.decompose ℬ x).support.sup id
    refine ⟨N, ?_⟩
    have hsum : ∑ i ∈ (DirectSum.decompose ℬ x).support, (DirectSum.decompose ℬ x i : B) ∈ F N := by
      refine sum_mem fun i hi ↦ ?_
      have hi_le : i < N + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      exact le_sum_submodule_of_mem (Finset.range (N + 1)) ℬ (Finset.mem_range.mpr hi_le)
        (DirectSum.decompose ℬ x i).property
    rwa [DirectSum.sum_support_decompose ℬ x] at hsum
  · have hmulp : ∀ i ∈ Finset.range (p + 1), ∀ u ∈ ℬ i, ∀ j ∈ Finset.range (q + 1), ∀ v ∈ ℬ j,
        u * v ∈ F (p + q) := by
      intro i hi u hu j hj v hv
      rw [Finset.mem_range] at hi hj
      refine le_sum_submodule_of_mem (Finset.range (p + q + 1)) ℬ
        (i := i + j) (Finset.mem_range.mpr (by omega)) ?_
      exact SetLike.GradedMul.mul_mem hu hv
    have hy_mem (i : ℕ) (hi : i ∈ Finset.range (p + 1)) (u : B) (hu : u ∈ ℬ i) :
        F q ≤ (F (p + q)).comap (LinearMap.mulLeft R u) :=
      sum_submodule_le_iff.mpr fun j hj v hv ↦ hmulp i hi u hu j hj v hv
    have hx_mem : F p ≤ (F (p + q)).comap (LinearMap.mulRight R y) :=
      sum_submodule_le_iff.mpr fun i hi u hu ↦ hy_mem i hi u hu hy
    exact hx_mem hx
  · let subdiagSet : Finset (ℕ × ℕ) :=
      (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun pq ↦ pq.1 + pq.2 ≤ n)
    let subdiagTerm : ℕ × ℕ → Submodule R (B ⊗[R] B) := fun pq ↦
      LinearMap.range (_root_.TensorProduct.map (F pq.1).subtype (F pq.2).subtype)
    let subdiag : Submodule R (B ⊗[R] B) := ∑ pq ∈ subdiagSet, subdiagTerm pq
    have hF : F n ≤ subdiag.comap (Coalgebra.comul (R := R)) := by
      refine sum_submodule_le_iff.mpr fun i hi u hu ↦ ?_
      rw [Finset.mem_range] at hi
      rw [Submodule.mem_comap]
      have hsub_i : ∑ ab ∈ Finset.antidiagonal i,
          LinearMap.range (_root_.TensorProduct.map (ℬ ab.1).subtype (ℬ ab.2).subtype) ≤
            subdiag := by
        refine sum_submodule_le_iff.mpr fun ab hab ↦ ?_
        rw [Finset.mem_antidiagonal] at hab
        have ha : ℬ ab.1 ≤ F ab.1 :=
          le_sum_submodule_of_mem (Finset.range (ab.1 + 1)) ℬ
            (Finset.mem_range.mpr (Nat.lt_succ_self ab.1))
        have hb : ℬ ab.2 ≤ F ab.2 :=
          le_sum_submodule_of_mem (Finset.range (ab.2 + 1)) ℬ
            (Finset.mem_range.mpr (Nat.lt_succ_self ab.2))
        refine (range_map_subtype_mono ha hb).trans
          (le_sum_submodule_of_mem subdiagSet subdiagTerm ?_)
        simp only [subdiagSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      exact hsub_i (IsConnectedGraded.comul_mem_antidiagonal (R := R) (ℬ := ℬ) hu)
    exact hF hx

end ConnectedFiltration

section AugmentationFiltration

variable {R B : Type*} [CommRing R] [Ring B] [Bialgebra R B]

variable (R) in
/-- The augmentation filtration `F_n^+ = F n ⊓ ker ε` cut out by `Coalgebra.counit` on `F n`. -/
def augFiltration (F : ℕ → Submodule R B) (n : ℕ) : Submodule R B :=
  F n ⊓ LinearMap.ker (Coalgebra.counit (R := R))

/-- Definitional unfolding of `Bialgebra.augFiltration`. -/
theorem augFiltration_def (F : ℕ → Submodule R B) (n : ℕ) :
    augFiltration R F n = F n ⊓ LinearMap.ker (Coalgebra.counit (R := R)) := rfl

/-- Membership characterization of `Bialgebra.augFiltration R F n`. -/
@[simp, grind =]
theorem mem_augFiltration_iff {F : ℕ → Submodule R B} {n : ℕ} {x : B} :
    x ∈ augFiltration R F n ↔ x ∈ F n ∧ Coalgebra.counit (R := R) x = 0 := by
  rw [augFiltration_def, Submodule.mem_inf, LinearMap.mem_ker]

/-- `augFiltration R F n` is a submodule of `F n`. -/
theorem augFiltration_le (F : ℕ → Submodule R B) (n : ℕ) : augFiltration R F n ≤ F n :=
  inf_le_left

/-- Monotonicity of `F` implies monotonicity of `augFiltration R F`. -/
theorem augFiltration_mono {F : ℕ → Submodule R B} (hmono : Monotone F) :
    Monotone (augFiltration R F) :=
  fun _ _ hmn ↦ inf_le_inf_right _ (hmono hmn)

/-- In a connected filtered `R`-bialgebra, `F_0^+ = ⊥`. -/
@[simp, grind =]
theorem augFiltration_zero_eq_bot (F : ℕ → Submodule R B) [IsConnectedFiltration R F] :
    augFiltration R F 0 = ⊥ := by
  rw [eq_bot_iff]
  rintro x hx
  rw [mem_augFiltration_iff] at hx
  obtain ⟨r, rfl⟩ := IsConnectedFiltration.zero_le_range (R := R) hx.1
  have hr : r = 0 := by simpa using hx.2
  simp [hr]

/-- Augmentation splitting `x = algebraMap R B (counit x) + augEnd R B x` in any ring bialgebra. -/
theorem eq_algebraMap_counit_add_augEnd (x : B) :
    x = algebraMap R B (Coalgebra.counit (R := R) x) + augEnd R B x := by
  simp [augEnd_apply]

/-- The augmentation projection `augEnd R B x` always has counit `0`. -/
@[grind =]
theorem counit_augEnd (x : B) : Coalgebra.counit (R := R) (augEnd R B x) = 0 := by
  simp [augEnd_apply]

/-- On an element of `ker (Coalgebra.counit)`, `augEnd R B` acts as the identity. -/
theorem augEnd_eq_self_of_counit_eq_zero {x : B} (hx : Coalgebra.counit (R := R) x = 0) :
    augEnd R B x = x := by
  simp [augEnd_apply, hx]

/-- For `x ∈ F n` in a connected filtered `R`-bialgebra, `augEnd R B x ∈ augFiltration R F n`. -/
theorem augEnd_mem_augFiltration (F : ℕ → Submodule R B) [IsConnectedFiltration R F]
    {n : ℕ} {x : B} (hx : x ∈ F n) : augEnd R B x ∈ augFiltration R F n := by
  rw [mem_augFiltration_iff]
  exact ⟨sub_mem hx (IsConnectedFiltration.algebraMap_mem F _ n), counit_augEnd x⟩

/-- In a connected filtered `R`-bialgebra, `augEnd R B` vanishes on `F 0`. -/
theorem augEnd_eq_zero_of_mem_zero (F : ℕ → Submodule R B) [IsConnectedFiltration R F]
    {x : B} (hx : x ∈ F 0) : augEnd R B x = 0 := by
  have hmem := augEnd_mem_augFiltration F hx
  rwa [augFiltration_zero_eq_bot, Submodule.mem_bot] at hmem

/-- **Sweedler--Takeuchi filtration lemma**: for any `n : ℕ` and `x ∈ F n` in a connected filtered
`R`-bialgebra (in particular for `n ≥ 1`), `(Φ ⊗ Φ)(Δ(x))` lies in the positive antidiagonal tensor
sum `∑_{p + q = n, p ≥ 1, q ≥ 1} im(F_p^+ ⊗ F_q^+ → B ⊗ B)` (which is `⊥` for `n ≤ 1`). -/
theorem map_augEnd_comul_mem_augFiltration (F : ℕ → Submodule R B) [IsConnectedFiltration R F]
    {n : ℕ} {x : B} (hx : x ∈ F n) :
    (_root_.TensorProduct.map (augEnd R B) (augEnd R B)) (Coalgebra.comul (R := R) x) ∈
      ∑ pq ∈ (Finset.antidiagonal n).filter (fun pq ↦ 1 ≤ pq.1 ∧ 1 ≤ pq.2),
        LinearMap.range
          (_root_.TensorProduct.map (augFiltration R F pq.1).subtype
            (augFiltration R F pq.2).subtype) := by
  let posSet : Finset (ℕ × ℕ) := (Finset.antidiagonal n).filter (fun pq ↦ 1 ≤ pq.1 ∧ 1 ≤ pq.2)
  let term : ℕ × ℕ → Submodule R (B ⊗[R] B) := fun pq ↦
    LinearMap.range (_root_.TensorProduct.map (augFiltration R F pq.1).subtype
      (augFiltration R F pq.2).subtype)
  let target : Submodule R (B ⊗[R] B) := ∑ pq ∈ posSet, term pq
  have hsub : ∑ pq ∈ Finset.antidiagonal n,
      LinearMap.range (_root_.TensorProduct.map (F pq.1).subtype (F pq.2).subtype) ≤
        target.comap (_root_.TensorProduct.map (augEnd R B) (augEnd R B)) := by
    refine sum_submodule_le_iff.mpr fun pq hpq ↦ ?_
    rw [Finset.mem_antidiagonal] at hpq
    rintro _ ⟨t, rfl⟩
    rw [Submodule.mem_comap]
    induction t using _root_.TensorProduct.inductionOn with
    | tmul u v =>
      simp only [_root_.TensorProduct.map_tmul, Submodule.subtype_apply]
      rcases pq with ⟨p, q⟩
      cases p with
      | zero =>
        rw [augEnd_eq_zero_of_mem_zero F u.property, _root_.TensorProduct.zero_tmul]
        exact zero_mem target
      | succ p' =>
        cases q with
        | zero =>
          rw [augEnd_eq_zero_of_mem_zero F v.property, _root_.TensorProduct.tmul_zero]
          exact zero_mem target
        | succ q' =>
          refine le_sum_submodule_of_mem posSet term (i := (p' + 1, q' + 1)) ?_ ?_
          · simp only [posSet, Finset.mem_filter, Finset.mem_antidiagonal] at hpq ⊢
            omega
          · exact ⟨⟨augEnd R B u.val, augEnd_mem_augFiltration F u.property⟩ ⊗ₜ[R]
              ⟨augEnd R B v.val, augEnd_mem_augFiltration F v.property⟩, rfl⟩
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, map_add]
      exact add_mem hz₁ hz₂
  exact hsub (IsConnectedFiltration.comul_mem (R := R) hx)

/-- **Reduced coproduct decomposition on `ker ε`**: in any ring `R`-bialgebra `B`, if
`Coalgebra.counit x = 0`, then `Δ(x) = x ⊗ 1 + 1 ⊗ x + (Φ ⊗ Φ)(Δ(x))`. -/
theorem comul_eq_tmul_one_add_one_tmul_add_map_augEnd_of_counit_eq_zero {x : B}
    (hx : Coalgebra.counit (R := R) x = 0) :
    Coalgebra.comul (R := R) x =
      x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x +
        (_root_.TensorProduct.map (augEnd R B) (augEnd R B)) (Coalgebra.comul (R := R) x) := by
  let e : B →ₗ[R] B := Algebra.linearMap R B ∘ₗ Coalgebra.counit
  have hmap : _root_.TensorProduct.map (augEnd R B) (augEnd R B) =
      LinearMap.id - _root_.TensorProduct.map LinearMap.id e -
        _root_.TensorProduct.map e LinearMap.id + _root_.TensorProduct.map e e := by
    apply _root_.TensorProduct.ext'
    intro a b
    simp only [augEnd_def, _root_.TensorProduct.map_tmul, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.id_apply, _root_.TensorProduct.sub_tmul,
      _root_.TensorProduct.tmul_sub, e]
    abel
  have hre : (_root_.TensorProduct.map LinearMap.id e) (Coalgebra.comul (R := R) x) =
      x ⊗ₜ[R] 1 := by
    have h1 := Coalgebra.lTensor_counit_comul (R := R) x
    have h2 : _root_.TensorProduct.map (LinearMap.id : B →ₗ[R] B) e =
        _root_.TensorProduct.map LinearMap.id (Algebra.linearMap R B) ∘ₗ
          (Coalgebra.counit (R := R) (A := B)).lTensor B := by
      apply _root_.TensorProduct.ext'; intro a b; rfl
    rw [h2, LinearMap.comp_apply, h1, _root_.TensorProduct.map_tmul, LinearMap.id_apply,
      Algebra.linearMap_apply, map_one]
  have hle : (_root_.TensorProduct.map e LinearMap.id) (Coalgebra.comul (R := R) x) =
      1 ⊗ₜ[R] x := by
    have h1 := Coalgebra.rTensor_counit_comul (R := R) x
    have h2 : _root_.TensorProduct.map e (LinearMap.id : B →ₗ[R] B) =
        _root_.TensorProduct.map (Algebra.linearMap R B) LinearMap.id ∘ₗ
          (Coalgebra.counit (R := R) (A := B)).rTensor B := by
      apply _root_.TensorProduct.ext'; intro a b; rfl
    rw [h2, LinearMap.comp_apply, h1, _root_.TensorProduct.map_tmul, LinearMap.id_apply,
      Algebra.linearMap_apply, map_one]
  have hee : (_root_.TensorProduct.map e e) (Coalgebra.comul (R := R) x) = 0 := by
    have h2 : _root_.TensorProduct.map e e =
        _root_.TensorProduct.map (Algebra.linearMap R B) e ∘ₗ
          (Coalgebra.counit (R := R) (A := B)).rTensor B := by
      apply _root_.TensorProduct.ext'; intro a b; rfl
    rw [h2, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul, _root_.TensorProduct.map_tmul]
    simp [e, hx]
  rw [hmap, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.id_apply,
    hre, hle, hee]
  abel

/-- **Reduced coproduct decomposition** for `x ∈ augFiltration R F n` in a filtered bialgebra. -/
theorem comul_eq_tmul_one_add_one_tmul_add_map_augEnd (F : ℕ → Submodule R B)
    {n : ℕ} {x : B} (hx : x ∈ augFiltration R F n) :
    Coalgebra.comul (R := R) x =
      x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x +
        (_root_.TensorProduct.map (augEnd R B) (augEnd R B)) (Coalgebra.comul (R := R) x) :=
  comul_eq_tmul_one_add_one_tmul_add_map_augEnd_of_counit_eq_zero
    ((mem_augFiltration_iff.mp hx).2)

end AugmentationFiltration

section TakeuchiFiltration

variable {R B : Type*} [CommRing R] [Ring B] [Bialgebra R B]

private lemma augEndConvPow_succ_comp_augEnd (k : ℕ) :
    augEndConvPow R B (k + 1) ∘ₗ augEnd R B = augEndConvPow R B (k + 1) := by
  ext y
  simp [augEnd_apply, map_sub]

/-- In a connected filtered `R`-bialgebra, `Φ^{* m}(x) = 0` whenever `x ∈ F n` and `m > n`. -/
theorem augEndConvPow_eq_zero_of_mem_filtration (F : ℕ → Submodule R B)
    [IsConnectedFiltration R F] :
    ∀ {n m : ℕ} {x : B}, m > n → x ∈ F n → augEndConvPow R B m x = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m x hmn hx
    cases n with
    | zero =>
      obtain ⟨r, rfl⟩ := IsConnectedFiltration.zero_le_range (R := R) hx
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hmn)
      exact augEndConvPow_succ_algebraMap k r
    | succ n' =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [augEndConvPow_succ]
      have hfactor : LinearMap.mul' R B ∘ₗ
          _root_.TensorProduct.map (augEnd R B) (augEndConvPow R B (j + 1)) =
        LinearMap.mul' R B ∘ₗ
          _root_.TensorProduct.map LinearMap.id (augEndConvPow R B (j + 1)) ∘ₗ
          _root_.TensorProduct.map (augEnd R B) (augEnd R B) := by
        rw [← _root_.TensorProduct.map_comp, LinearMap.id_comp, augEndConvPow_succ_comp_augEnd]
      let g : B ⊗[R] B →ₗ[R] B :=
        LinearMap.mul' R B ∘ₗ _root_.TensorProduct.map LinearMap.id (augEndConvPow R B (j + 1))
      change (LinearMap.mul' R B ∘ₗ
        _root_.TensorProduct.map (augEnd R B) (augEndConvPow R B (j + 1)))
          (Coalgebra.comul (R := R) x) = 0
      rw [hfactor]
      change g ((_root_.TensorProduct.map (augEnd R B) (augEnd R B))
        (Coalgebra.comul (R := R) x)) = 0
      rw [← LinearMap.mem_ker]
      refine (sum_submodule_le_iff.mpr fun pq hpq ↦ ?_)
        (map_augEnd_comul_mem_augFiltration F hx)
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hpq
      rintro _ ⟨t, rfl⟩
      rw [LinearMap.mem_ker]
      induction t using _root_.TensorProduct.inductionOn with
      | tmul u v =>
        simp only [g, LinearMap.comp_apply, _root_.TensorProduct.map_tmul,
          Submodule.subtype_apply, LinearMap.id_apply, LinearMap.mul'_apply]
        have hv : v.val ∈ F pq.2 := (mem_augFiltration_iff.mp v.property).1
        rw [ih pq.2 (by omega) (by omega) hv, mul_zero]
      | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂, add_zero]

/-- **Takeuchi's theorem for connected filtered bialgebras**: every connected `ℕ`-filtered
`R`-bialgebra is Takeuchi conilpotent. -/
theorem IsConnectedFiltration.isTakeuchiConilpotent (F : ℕ → Submodule R B)
    [IsConnectedFiltration R F] : IsTakeuchiConilpotent R B :=
  ⟨fun b ↦ by
    obtain ⟨n, hn⟩ := IsConnectedFiltration.exhaustive (R := R) (F := F) b
    exact ⟨n + 1, fun m hm ↦ augEndConvPow_eq_zero_of_mem_filtration F hm hn⟩⟩

/-- Canonical `R`-Hopf algebra structure on a connected `ℕ`-filtered `R`-bialgebra `(B, F)` with
Takeuchi's antipode. -/
@[instance_reducible]
noncomputable def hopfAlgebraOfConnectedFiltration (F : ℕ → Submodule R B)
    [IsConnectedFiltration R F] : HopfAlgebra R B :=
  let _ : IsTakeuchiConilpotent R B := IsConnectedFiltration.isTakeuchiConilpotent F
  hopfAlgebraOfTakeuchiConilpotent R B

/-- Definitional unfolding of `Bialgebra.hopfAlgebraOfConnectedFiltration`. -/
theorem hopfAlgebraOfConnectedFiltration_def (F : ℕ → Submodule R B)
    [IsConnectedFiltration R F] :
    hopfAlgebraOfConnectedFiltration (R := R) F =
      @hopfAlgebraOfTakeuchiConilpotent R B _ _ _
        (IsConnectedFiltration.isTakeuchiConilpotent F) := rfl

/-- The antipode of `Bialgebra.hopfAlgebraOfConnectedFiltration F` is `takeuchiAntipode R B`. -/
theorem hopfAlgebraOfConnectedFiltration_antipode (F : ℕ → Submodule R B)
    [IsConnectedFiltration R F] :
    @HopfAlgebra.antipode R B _ _
      (hopfAlgebraOfConnectedFiltration (R := R) F).toHopfAlgebraStruct =
        @takeuchiAntipode R B _ _ _ (IsConnectedFiltration.isTakeuchiConilpotent F) := rfl

/-- Uniqueness of the `R`-Hopf algebra structure on a connected filtered `R`-bialgebra extending
its underlying `Bialgebra R B` structure. -/
theorem eq_hopfAlgebraOfConnectedFiltration (F : ℕ → Submodule R B) [IsConnectedFiltration R F]
    (instH : HopfAlgebra R B) (hB : instH.toBialgebra = ‹Bialgebra R B›) :
    instH = hopfAlgebraOfConnectedFiltration (R := R) F :=
  let _ : IsTakeuchiConilpotent R B := IsConnectedFiltration.isTakeuchiConilpotent F
  eq_hopfAlgebraOfTakeuchiConilpotent instH hB

/-- Finite-sum evaluation of `takeuchiAntipode` on filtration stage `F n`: for `x ∈ F n`,
`takeuchiAntipode R B x = ∑ m ∈ Finset.range (n + 1), (-1)^m • Φ^{* m}(x)`. -/
theorem takeuchiAntipode_apply_of_mem_filtration (F : ℕ → Submodule R B)
    [IsConnectedFiltration R F] [IsTakeuchiConilpotent R B] {n : ℕ} {x : B} (hx : x ∈ F n) :
    takeuchiAntipode R B x =
      ∑ m ∈ Finset.range (n + 1), (-1 : ℤ) ^ m • augEndConvPow R B m x :=
  takeuchiAntipode_apply_of_forall_ge x (n + 1) fun _ hm ↦
    augEndConvPow_eq_zero_of_mem_filtration F hm hx

/-- On degree `0` of a connected filtered `R`-bialgebra, `takeuchiAntipode` fixes `x`. -/
theorem takeuchiAntipode_of_mem_filtration_zero (F : ℕ → Submodule R B)
    [IsConnectedFiltration R F] [IsTakeuchiConilpotent R B] {x : B} (hx : x ∈ F 0) :
    takeuchiAntipode R B x = x := by
  rw [takeuchiAntipode_apply_of_mem_filtration F hx]
  obtain ⟨r, rfl⟩ := IsConnectedFiltration.zero_le_range (R := R) hx
  simp

/-- On the degree-`1` augmentation stage `augFiltration R F 1`, `takeuchiAntipode` negates `x`. -/
theorem takeuchiAntipode_of_mem_augFiltration_one (F : ℕ → Submodule R B)
    [IsConnectedFiltration R F] [IsTakeuchiConilpotent R B] {x : B}
    (hx : x ∈ augFiltration R F 1) : takeuchiAntipode R B x = -x := by
  rw [mem_augFiltration_iff] at hx
  rw [takeuchiAntipode_apply_of_mem_filtration F hx.1]
  simp [Finset.sum_range_succ, hx.2]

end TakeuchiFiltration

end Bialgebra

namespace HopfAlgebra

section RecursiveAntipode

variable {R B : Type*} [CommRing R] [Ring B] [HopfAlgebra R B]

private lemma eq_neg_sub_of_add_add_eq_zero {G : Type*} [AddCommGroup G] {a b c : G}
    (h : a + b + c = 0) : a = -b - c := by
  have h1 : a + (b + c) = 0 := by rwa [← add_assoc]
  rw [eq_neg_of_add_eq_zero_left h1, neg_add_rev, add_comm, sub_eq_add_neg]

/-- **Left recursive antipode formula**: in any ring `R`-Hopf algebra `B`, for every `x : B` with
`Coalgebra.counit x = 0`,
`S(x) = -x - μ(((S ∘ Φ) ⊗ Φ)(Δ(x)))`. -/
theorem antipode_eq_neg_sub_mul_antipode_augEnd_comul {x : B}
    (hx : Coalgebra.counit (R := R) x = 0) :
    HopfAlgebra.antipode (R := R) x =
      -x - (LinearMap.mul' R B ∘ₗ
        _root_.TensorProduct.map (HopfAlgebra.antipode (R := R) ∘ₗ Bialgebra.augEnd R B)
          (Bialgebra.augEnd R B)) (Coalgebra.comul (R := R) x) := by
  have hconv := LinearMap.congr_fun (HopfAlgebra.mul_antipode_rTensor_comul (R := R) (A := B)) x
  simp only [LinearMap.comp_apply, hx, map_zero] at hconv
  have hcomp : ((HopfAlgebra.antipode (R := R)).rTensor B)
      ((_root_.TensorProduct.map (Bialgebra.augEnd R B) (Bialgebra.augEnd R B))
        (Coalgebra.comul (R := R) x)) =
      (_root_.TensorProduct.map (HopfAlgebra.antipode (R := R) ∘ₗ Bialgebra.augEnd R B)
        (Bialgebra.augEnd R B)) (Coalgebra.comul (R := R) x) := by
    have hfn : (HopfAlgebra.antipode (R := R)).rTensor B ∘ₗ
        _root_.TensorProduct.map (Bialgebra.augEnd R B) (Bialgebra.augEnd R B) =
        _root_.TensorProduct.map (HopfAlgebra.antipode (R := R) ∘ₗ Bialgebra.augEnd R B)
          (Bialgebra.augEnd R B) := by
      rw [LinearMap.rTensor_def, ← _root_.TensorProduct.map_comp, LinearMap.id_comp]
    exact LinearMap.congr_fun hfn (Coalgebra.comul (R := R) x)
  have hrw : (LinearMap.mul' R B) ((HopfAlgebra.antipode (R := R)).rTensor B
      (Coalgebra.comul (R := R) x)) =
      HopfAlgebra.antipode (R := R) x + x +
        (LinearMap.mul' R B ∘ₗ
          _root_.TensorProduct.map (HopfAlgebra.antipode (R := R) ∘ₗ Bialgebra.augEnd R B)
            (Bialgebra.augEnd R B)) (Coalgebra.comul (R := R) x) := by
    let Sr : B ⊗[R] B →ₗ[R] B ⊗[R] B := (HopfAlgebra.antipode (R := R)).rTensor B
    conv_lhs =>
      rw [Bialgebra.comul_eq_tmul_one_add_one_tmul_add_map_augEnd_of_counit_eq_zero hx]
    change (LinearMap.mul' R B) (Sr (x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x +
      (_root_.TensorProduct.map (Bialgebra.augEnd R B) (Bialgebra.augEnd R B))
        (Coalgebra.comul (R := R) x))) = _
    rw [map_add Sr, map_add Sr]
    simp only [Sr, LinearMap.rTensor_tmul, HopfAlgebra.antipode_one, hcomp, map_add,
      LinearMap.mul'_apply, mul_one, one_mul, LinearMap.comp_apply]
  rw [hrw] at hconv
  exact eq_neg_sub_of_add_add_eq_zero hconv

/-- **Right recursive antipode formula**: in any ring `R`-Hopf algebra `B`, for every `x : B` with
`Coalgebra.counit x = 0`,
`S(x) = -x - μ((Φ ⊗ (S ∘ Φ))(Δ(x)))`. -/
theorem antipode_eq_neg_sub_mul_augEnd_antipode_comul {x : B}
    (hx : Coalgebra.counit (R := R) x = 0) :
    HopfAlgebra.antipode (R := R) x =
      -x - (LinearMap.mul' R B ∘ₗ
        _root_.TensorProduct.map (Bialgebra.augEnd R B)
          (HopfAlgebra.antipode (R := R) ∘ₗ Bialgebra.augEnd R B))
            (Coalgebra.comul (R := R) x) := by
  have hconv := LinearMap.congr_fun (HopfAlgebra.mul_antipode_lTensor_comul (R := R) (A := B)) x
  simp only [LinearMap.comp_apply, hx, map_zero] at hconv
  have hcomp : ((HopfAlgebra.antipode (R := R)).lTensor B)
      ((_root_.TensorProduct.map (Bialgebra.augEnd R B) (Bialgebra.augEnd R B))
        (Coalgebra.comul (R := R) x)) =
      (_root_.TensorProduct.map (Bialgebra.augEnd R B)
        (HopfAlgebra.antipode (R := R) ∘ₗ Bialgebra.augEnd R B)) (Coalgebra.comul (R := R) x) := by
    have hfn : (HopfAlgebra.antipode (R := R)).lTensor B ∘ₗ
        _root_.TensorProduct.map (Bialgebra.augEnd R B) (Bialgebra.augEnd R B) =
        _root_.TensorProduct.map (Bialgebra.augEnd R B)
          (HopfAlgebra.antipode (R := R) ∘ₗ Bialgebra.augEnd R B) := by
      rw [LinearMap.lTensor_def, ← _root_.TensorProduct.map_comp, LinearMap.id_comp]
    exact LinearMap.congr_fun hfn (Coalgebra.comul (R := R) x)
  have hrw : (LinearMap.mul' R B) ((HopfAlgebra.antipode (R := R)).lTensor B
      (Coalgebra.comul (R := R) x)) =
      HopfAlgebra.antipode (R := R) x + x +
        (LinearMap.mul' R B ∘ₗ
          _root_.TensorProduct.map (Bialgebra.augEnd R B)
            (HopfAlgebra.antipode (R := R) ∘ₗ Bialgebra.augEnd R B))
              (Coalgebra.comul (R := R) x) := by
    let Sl : B ⊗[R] B →ₗ[R] B ⊗[R] B := (HopfAlgebra.antipode (R := R)).lTensor B
    conv_lhs =>
      rw [Bialgebra.comul_eq_tmul_one_add_one_tmul_add_map_augEnd_of_counit_eq_zero hx]
    change (LinearMap.mul' R B) (Sl (x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x +
      (_root_.TensorProduct.map (Bialgebra.augEnd R B) (Bialgebra.augEnd R B))
        (Coalgebra.comul (R := R) x))) = _
    rw [map_add Sl, map_add Sl]
    simp only [Sl, LinearMap.lTensor_tmul, HopfAlgebra.antipode_one, hcomp, map_add,
      LinearMap.mul'_apply, mul_one, one_mul, LinearMap.comp_apply]
    rw [add_comm x (HopfAlgebra.antipode (R := R) x)]
  rw [hrw] at hconv
  exact eq_neg_sub_of_add_add_eq_zero hconv

/-- **Explicit `Finset` left recursive antipode formula**: if `Coalgebra.counit x = 0` and
`Δ(x) - x ⊗ 1 - 1 ⊗ x = ∑ i ∈ s, x' i ⊗ x'' i`, then `S(x) = -x - ∑ i ∈ s, S(x' i) * x'' i`. -/
theorem antipode_eq_neg_sub_sum_antipode_mul_of_comul_sub {ι : Type*} (s : Finset ι)
    (x : B) (x' x'' : ι → B) (hx : Coalgebra.counit (R := R) x = 0)
    (hcomul : Coalgebra.comul (R := R) x - x ⊗ₜ[R] 1 - 1 ⊗ₜ[R] x =
      ∑ i ∈ s, x' i ⊗ₜ[R] x'' i) :
    HopfAlgebra.antipode (R := R) x =
      -x - ∑ i ∈ s, HopfAlgebra.antipode (R := R) (x' i) * x'' i := by
  have hdec : Coalgebra.comul (R := R) x =
      x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x + ∑ i ∈ s, x' i ⊗ₜ[R] x'' i := by
    calc Coalgebra.comul (R := R) x
        = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x + (Coalgebra.comul (R := R) x - x ⊗ₜ[R] 1 - 1 ⊗ₜ[R] x) := by abel
      _ = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x + ∑ i ∈ s, x' i ⊗ₜ[R] x'' i := by rw [hcomul]
  have hconv := LinearMap.congr_fun (HopfAlgebra.mul_antipode_rTensor_comul (R := R) (A := B)) x
  simp only [LinearMap.comp_apply, hx, map_zero] at hconv
  have hlhs : (LinearMap.mul' R B) ((HopfAlgebra.antipode (R := R)).rTensor B
      (Coalgebra.comul (R := R) x)) =
      HopfAlgebra.antipode (R := R) x + x +
        ∑ i ∈ s, HopfAlgebra.antipode (R := R) (x' i) * x'' i := by
    let Sr : B ⊗[R] B →ₗ[R] B ⊗[R] B := (HopfAlgebra.antipode (R := R)).rTensor B
    rw [hdec]
    change (LinearMap.mul' R B) (Sr (x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x + ∑ i ∈ s, x' i ⊗ₜ[R] x'' i)) = _
    rw [map_add Sr, map_add Sr, map_sum Sr]
    simp only [Sr, LinearMap.rTensor_tmul, HopfAlgebra.antipode_one, map_add, map_sum,
      LinearMap.mul'_apply, mul_one, one_mul]
  rw [hlhs] at hconv
  exact eq_neg_sub_of_add_add_eq_zero hconv

/-- **Explicit `Finset` right recursive antipode formula**: if `Coalgebra.counit x = 0` and
`Δ(x) - x ⊗ 1 - 1 ⊗ x = ∑ i ∈ s, x' i ⊗ x'' i`, then `S(x) = -x - ∑ i ∈ s, x' i * S(x'' i)`. -/
theorem antipode_eq_neg_sub_sum_mul_antipode_of_comul_sub {ι : Type*} (s : Finset ι)
    (x : B) (x' x'' : ι → B) (hx : Coalgebra.counit (R := R) x = 0)
    (hcomul : Coalgebra.comul (R := R) x - x ⊗ₜ[R] 1 - 1 ⊗ₜ[R] x =
      ∑ i ∈ s, x' i ⊗ₜ[R] x'' i) :
    HopfAlgebra.antipode (R := R) x =
      -x - ∑ i ∈ s, x' i * HopfAlgebra.antipode (R := R) (x'' i) := by
  have hdec : Coalgebra.comul (R := R) x =
      x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x + ∑ i ∈ s, x' i ⊗ₜ[R] x'' i := by
    calc Coalgebra.comul (R := R) x
        = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x + (Coalgebra.comul (R := R) x - x ⊗ₜ[R] 1 - 1 ⊗ₜ[R] x) := by abel
      _ = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x + ∑ i ∈ s, x' i ⊗ₜ[R] x'' i := by rw [hcomul]
  have hconv := LinearMap.congr_fun (HopfAlgebra.mul_antipode_lTensor_comul (R := R) (A := B)) x
  simp only [LinearMap.comp_apply, hx, map_zero] at hconv
  have hlhs : (LinearMap.mul' R B) ((HopfAlgebra.antipode (R := R)).lTensor B
      (Coalgebra.comul (R := R) x)) =
      HopfAlgebra.antipode (R := R) x + x +
        ∑ i ∈ s, x' i * HopfAlgebra.antipode (R := R) (x'' i) := by
    let Sl : B ⊗[R] B →ₗ[R] B ⊗[R] B := (HopfAlgebra.antipode (R := R)).lTensor B
    rw [hdec]
    change (LinearMap.mul' R B) (Sl (x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x + ∑ i ∈ s, x' i ⊗ₜ[R] x'' i)) = _
    rw [map_add Sl, map_add Sl, map_sum Sl]
    simp only [Sl, LinearMap.lTensor_tmul, HopfAlgebra.antipode_one, map_add, map_sum,
      LinearMap.mul'_apply, mul_one, one_mul]
    rw [add_comm x (HopfAlgebra.antipode (R := R) x)]
  rw [hlhs] at hconv
  exact eq_neg_sub_of_add_add_eq_zero hconv

end RecursiveAntipode

end HopfAlgebra

namespace BialgHom

section AntipodeFunctoriality

/-- Any `R`-bialgebra homomorphism `f : A →ₐc[R] B` between `R`-Hopf algebras intertwines the
antipodes as linear maps: `f ∘ₗ antipode = antipode ∘ₗ f`. -/
theorem comp_antipode {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [HopfAlgebra R A] [HopfAlgebra R B] (f : A →ₐc[R] B) :
    f.toLinearMap.comp (HopfAlgebra.antipode R (A := A)) =
      (HopfAlgebra.antipode R (A := B)).comp f.toLinearMap :=
  BialgHomClass.coe_comp_antipode f

/-- Pointwise antipode preservation `f (antipode a) = antipode (f a)` for `f : A →ₐc[R] B`. -/
theorem map_antipode {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [HopfAlgebra R A] [HopfAlgebra R B] (f : A →ₐc[R] B) (a : A) :
    f (HopfAlgebra.antipode R a) = HopfAlgebra.antipode R (f a) :=
  BialgHomClass.map_antipode f a

/-- Any `R`-bialgebra homomorphism `f : A →ₐc[R] B` between Takeuchi conilpotent `R`-bialgebras
intertwines `Bialgebra.takeuchiAntipode`. -/
@[simp]
theorem map_takeuchiAntipode {R A B : Type*} [CommRing R] [Ring A] [Bialgebra R A]
    [Bialgebra.IsTakeuchiConilpotent R A] [Ring B] [Bialgebra R B]
    [Bialgebra.IsTakeuchiConilpotent R B] (f : A →ₐc[R] B) (a : A) :
    f (Bialgebra.takeuchiAntipode R A a) = Bialgebra.takeuchiAntipode R B (f a) := by
  let _ : HopfAlgebra R A := Bialgebra.hopfAlgebraOfTakeuchiConilpotent R A
  let _ : HopfAlgebra R B := Bialgebra.hopfAlgebraOfTakeuchiConilpotent R B
  exact BialgHomClass.map_antipode f a

/-- Any `R`-bialgebra homomorphism `f : A →ₐc[R] B` between connected `ℕ`-filtered `R`-bialgebras
intertwines the antipodes of `Bialgebra.hopfAlgebraOfConnectedFiltration`. -/
theorem map_hopfAlgebraOfConnectedFiltration_antipode {R A B : Type*} [CommRing R]
    [Ring A] [Bialgebra R A] [Ring B] [Bialgebra R B]
    (F_A : ℕ → Submodule R A) [Bialgebra.IsConnectedFiltration R F_A]
    (F_B : ℕ → Submodule R B) [Bialgebra.IsConnectedFiltration R F_B]
    (f : A →ₐc[R] B) (a : A) :
    f (@HopfAlgebra.antipode R A _ _
        (Bialgebra.hopfAlgebraOfConnectedFiltration (R := R) F_A).toHopfAlgebraStruct a) =
      @HopfAlgebra.antipode R B _ _
        (Bialgebra.hopfAlgebraOfConnectedFiltration (R := R) F_B).toHopfAlgebraStruct (f a) := by
  let _ : HopfAlgebra R A := Bialgebra.hopfAlgebraOfConnectedFiltration (R := R) F_A
  let _ : HopfAlgebra R B := Bialgebra.hopfAlgebraOfConnectedFiltration (R := R) F_B
  exact BialgHomClass.map_antipode f a

end AntipodeFunctoriality

end BialgHom

namespace Bialgebra

section Witnesses

/-- Positive non-vacuity witness on `Polynomial ℤ`: the cumulative degree filtration
`n ↦ ∑ i ∈ Finset.range (n + 1), Polynomial.monomialSubmodule ℤ i` is a connected `ℕ`-filtration,
contains the genuinely non-homogeneous polynomial `X ^ 2 + X + 1` in filtration degree `2` (and
not in any single homogeneous submodule `monomialSubmodule ℤ k`), and evaluates
`takeuchiAntipode ℤ (Polynomial ℤ) (X ^ 2 + X + 1) = X ^ 2 - X + 1`. -/
theorem polynomial_int_connectedFiltration_antipode_witness :
    let F : ℕ → Submodule ℤ (Polynomial ℤ) :=
      fun n ↦ ∑ i ∈ Finset.range (n + 1), Polynomial.monomialSubmodule ℤ i
    Nontrivial (Polynomial ℤ) ∧
      IsConnectedFiltration ℤ F ∧
      (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) ∈ F 2 ∧
      (∀ k : ℕ, (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) ∉
        Polynomial.monomialSubmodule ℤ k) ∧
      takeuchiAntipode ℤ (Polynomial ℤ) (Polynomial.X ^ 2 + Polynomial.X + 1) =
        Polynomial.X ^ 2 - Polynomial.X + 1 := by
  let F : ℕ → Submodule ℤ (Polynomial ℤ) :=
    fun n ↦ ∑ i ∈ Finset.range (n + 1), Polynomial.monomialSubmodule ℤ i
  have hconn : IsConnectedFiltration ℤ F :=
    IsConnectedGraded.isConnectedFiltration (Polynomial.monomialSubmodule ℤ)
  have hmem2 : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) ∈ F 2 := by
    have hX2 : (Polynomial.X ^ 2 : Polynomial ℤ) ∈ F 2 :=
      le_sum_submodule_of_mem (Finset.range 3) (Polynomial.monomialSubmodule ℤ)
        (i := 2) (by decide) (Polynomial.X_pow_mem_monomialSubmodule ℤ 2)
    have hX1 : (Polynomial.X : Polynomial ℤ) ∈ F 2 :=
      le_sum_submodule_of_mem (Finset.range 3) (Polynomial.monomialSubmodule ℤ)
        (i := 1) (by decide) (Polynomial.X_mem_monomialSubmodule ℤ)
    have h1 : (1 : Polynomial ℤ) ∈ F 2 :=
      @IsConnectedFiltration.one_mem ℤ (Polynomial ℤ) _ _ _ F hconn 2
    exact add_mem (add_mem hX2 hX1) h1
  have hnonhomog : ∀ k : ℕ, (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) ∉
      Polynomial.monomialSubmodule ℤ k := by
    rintro k ⟨r, hr⟩
    by_cases hk0 : k = 0
    · subst hk0
      have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) hr
      rw [Polynomial.coeff_monomial] at hc
      simp [Polynomial.coeff_one] at hc
    · have hc := congrArg (Coalgebra.counit (R := ℤ)) hr
      simp [hk0] at hc
  have hant : takeuchiAntipode ℤ (Polynomial ℤ) (Polynomial.X ^ 2 + Polynomial.X + 1) =
      Polynomial.X ^ 2 - Polynomial.X + 1 := by
    let _ : HopfAlgebra ℤ (Polynomial ℤ) := hopfAlgebraOfTakeuchiConilpotent ℤ (Polynomial ℤ)
    have hS : takeuchiAntipode ℤ (Polynomial ℤ) = HopfAlgebra.antipode (R := ℤ) := rfl
    have hSX : HopfAlgebra.antipode (R := ℤ) (Polynomial.X : Polynomial ℤ) = -Polynomial.X :=
      takeuchiAntipode_of_mem_one (ℬ := Polynomial.monomialSubmodule ℤ)
        (Polynomial.X_mem_monomialSubmodule ℤ)
    have hSX2 : HopfAlgebra.antipode (R := ℤ) (Polynomial.X ^ 2 : Polynomial ℤ) =
        Polynomial.X ^ 2 := by
      rw [sq, HopfAlgebra.antipode_mul_antidistrib, hSX, neg_mul_neg, ← sq]
    rw [hS, map_add, map_add, hSX2, hSX, HopfAlgebra.antipode_one]
    ring
  exact ⟨inferInstance, hconn, hmem2, hnonhomog, hant⟩

/-- Negative sharpness witness on `Bialgebra.ProdCounit ℤ ℤ`: the constant filtration `fun _ ↦ ⊤`
is monotone, exhaustive, multiplicatively compatible, and coalgebra-compatible, yet violates
degree-zero connectedness `¬ IsConnectedFiltration ℤ (fun _ ↦ ⊤)` and `ProdCounit ℤ ℤ` admits no
left or right convolution inverse of `LinearMap.id` (hence no `HopfAlgebra` structure). -/
theorem prodCounit_int_not_isConnectedFiltration_top :
    let B := Bialgebra.ProdCounit ℤ ℤ
    let F : ℕ → Submodule ℤ B := fun _ ↦ ⊤
    Nontrivial B ∧
      Monotone F ∧
      (∀ x : B, ∃ n : ℕ, x ∈ F n) ∧
      (1 : B) ∈ F 0 ∧
      (∀ ⦃p q : ℕ⦄ ⦃x y : B⦄, x ∈ F p → y ∈ F q → x * y ∈ F (p + q)) ∧
      (∀ ⦃n : ℕ⦄ ⦃x : B⦄, x ∈ F n →
        Coalgebra.comul (R := ℤ) x ∈
          ∑ pq ∈ Finset.antidiagonal n,
            LinearMap.range (_root_.TensorProduct.map (F pq.1).subtype (F pq.2).subtype)) ∧
      ¬ IsConnectedFiltration ℤ F ∧
      ¬ ∃ S : B →ₗ[ℤ] B, toConv S * toConv LinearMap.id = 1 := by
  let B := Bialgebra.ProdCounit ℤ ℤ
  let F : ℕ → Submodule ℤ B := fun _ ↦ ⊤
  have hnt : Nontrivial B := ⟨⟨1, 0, fun h ↦ one_ne_zero (congrArg ProdCounit.fst h)⟩⟩
  have hcomul : ∀ ⦃n : ℕ⦄ ⦃x : B⦄, x ∈ F n →
      Coalgebra.comul (R := ℤ) x ∈
        ∑ pq ∈ Finset.antidiagonal n,
          LinearMap.range (_root_.TensorProduct.map (F pq.1).subtype (F pq.2).subtype) := by
    intro n x _
    have h0n : (0, n) ∈ Finset.antidiagonal n := by simp
    refine le_sum_submodule_of_mem (Finset.antidiagonal n)
      (fun pq ↦ LinearMap.range (_root_.TensorProduct.map (F pq.1).subtype (F pq.2).subtype))
      h0n ?_
    have htop : LinearMap.range
        (_root_.TensorProduct.map (⊤ : Submodule ℤ B).subtype (⊤ : Submodule ℤ B).subtype) = ⊤ := by
      rw [eq_top_iff]
      rintro z -
      induction z using _root_.TensorProduct.inductionOn with
      | tmul u v => exact ⟨⟨u, trivial⟩ ⊗ₜ[ℤ] ⟨v, trivial⟩, rfl⟩
      | add z₁ z₂ hz₁ hz₂ => exact add_mem hz₁ hz₂
    change Coalgebra.comul (R := ℤ) x ∈
      LinearMap.range (_root_.TensorProduct.map (⊤ : Submodule ℤ B).subtype
        (⊤ : Submodule ℤ B).subtype)
    rw [htop]
    trivial
  have hnotconn : ¬ IsConnectedFiltration ℤ F := by
    intro hconn
    have h10 : (⟨1, 0⟩ : B) ∈ F 0 := trivial
    obtain ⟨r, hr⟩ :=
      @IsConnectedFiltration.zero_le_range ℤ B _ _ _ F hconn (⟨1, 0⟩ : B) h10
    have hr_alg : algebraMap ℤ B r = ⟨1, 0⟩ := hr
    rw [ProdCounit.algebraMap_apply] at hr_alg
    have hfst : r = 1 := by simpa using congrArg ProdCounit.fst hr_alg
    have hsnd : r = 0 := congrArg ProdCounit.snd hr_alg
    omega
  exact ⟨hnt, monotone_const, fun _ ↦ ⟨0, trivial⟩, trivial, fun _ _ _ _ _ _ ↦ trivial,
    hcomul, hnotconn, ProdCounit.not_exists_left_conv_inv_id⟩

end Witnesses

end Bialgebra
