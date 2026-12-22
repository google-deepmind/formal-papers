module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Subspace Union Avoidance and General-Position Linear Maps

This module develops sharp finite subspace union avoidance over fields and the theory of
general-position linear maps: finite union avoidance for up to `ENat.card F` proper subspaces
(with `[Infinite F]` specializations), the `LinearMap.InGeneralPosition` predicate over division
rings and its functoriality API, Grassmann intersection-dimension preservation lemmas, sharp
existence under `finrank F V ≤ finrank F W ∨ Fintype.card ι ≤ ENat.card F`, the Babai--Frankl
product bound, the `[Infinite F]` corollary, and concrete `ZMod 3` / `ZMod 2` witnesses.

## Main declarations

* `Submodule.exists_notMem_of_card_le_enatCard`,
  `Submodule.exists_ne_zero_notMem_of_card_le_enatCard`,
  `Submodule.exists_notMem_of_infinite`, `Submodule.exists_ne_zero_notMem_of_infinite`.
* `LinearMap.InGeneralPosition`, `LinearMap.inGeneralPosition_def`,
  `LinearMap.inGeneralPosition_iff`, `LinearMap.InGeneralPosition.apply_finrank`,
  `LinearMap.InGeneralPosition.finrank_map_eq_of_le`,
  `LinearMap.InGeneralPosition.finrank_map_eq_right`,
  `LinearMap.InGeneralPosition.of_injective`,
  `LinearMap.InGeneralPosition.comp_linearEquiv_left`,
  `LinearMap.InGeneralPosition.comp_linearEquiv_right`,
  `LinearMap.InGeneralPosition.comp_injective`,
  `LinearMap.InGeneralPosition.comp_injective_left`,
  `LinearMap.inGeneralPosition_comp_linearEquiv_left`,
  `LinearMap.inGeneralPosition_comp_linearEquiv_right`,
  `LinearMap.inGeneralPosition_comp_linearEquiv_right_map`,
  `LinearMap.InGeneralPosition.reindex`, `LinearMap.inGeneralPosition_of_isEmpty`.
* `Submodule.finrank_map_inf_eq_finrank_inf`, `Submodule.map_inf_eq_bot_iff_inf_eq_bot`,
  `LinearMap.InGeneralPosition.finrank_map_inf_eq`: Grassmann intersection-dimension and
  trivial-intersection preservation helpers.
* `LinearMap.exists_inGeneralPosition_of_le_enatCard`,
  `LinearMap.exists_inGeneralPosition_of_mul_lt_enatCard`,
  `LinearMap.exists_inGeneralPosition_of_infinite`.
* `LinearMap.exists_inGeneralPosition_zmod_three`,
  `LinearMap.exists_not_exists_inGeneralPosition_zmod_two`.

## References

* Erfei Yue, Benjian Lv, Péter Sziklai, Kaishun Wang, *A Bollob\'ass-type theorem on singular
  linear spaces*, arXiv:2408.05630 (2024) (source licensed under CC BY 4.0).
-/

public section

section SubspaceAvoidance

namespace Submodule

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Sharp finite union avoidance for subspaces over a field $F$: if $(U_i)_{i \in s}$ is a finite
family of proper $F$-subspaces of $V$ with $|s| \le |F|$ in $\mathbb{N}_\infty$, then there exists
a vector $v \in V$ lying outside every $U_i$ ($i \in s$). -/
theorem exists_notMem_of_card_le_enatCard (s : Finset ι) (U : ι → Submodule F V)
    (hU : ∀ i ∈ s, U i ≠ ⊤) (hcard : (s.card : ℕ∞) ≤ ENat.card F) :
    ∃ v : V, ∀ i ∈ s, v ∉ U i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun i hi ↦ by simp at hi⟩
  | insert j s hj ih =>
    have hcard_lt : (s.card : ℕ∞) < ENat.card F := by
      rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one] at hcard
      exact lt_of_lt_of_le ENat.natCast_lt_succ hcard
    obtain ⟨y, hy⟩ := ih (fun i hi ↦ hU i (Finset.mem_insert_of_mem hi)) hcard_lt.le
    by_cases hyj : y ∈ U j
    · obtain ⟨x, hx⟩ := SetLike.exists_notMem_of_ne_top (U j) (hU j (Finset.mem_insert_self j s))
      let bad : ι → Set F := fun i ↦ {t : F | x + t • y ∈ U i}
      have hbad_sub : ∀ i ∈ s, (bad i).Subsingleton := fun i hi t₁ ht₁ t₂ ht₂ ↦ by
        have hdiff : (t₁ - t₂) • y ∈ U i := by
          simpa [sub_smul, add_sub_add_left_eq_sub] using (U i).sub_mem ht₁ ht₂
        by_contra hne
        exact hy i hi (((U i).smul_mem_iff (sub_ne_zero.mpr hne)).mp hdiff)
      have henc : (⋃ i ∈ s, bad i).encard < (Set.univ : Set F).encard := by
        calc (⋃ i ∈ s, bad i).encard
            ≤ ∑ i ∈ s, (bad i).encard := s.set_encard_biUnion_le bad
          _ ≤ ∑ _i ∈ s, (1 : ℕ∞) := Finset.sum_le_sum fun i hi ↦
              Set.encard_le_one_iff_subsingleton.mpr (hbad_sub i hi)
          _ = s.card := by simp
          _ < ENat.card F := hcard_lt
          _ = (Set.univ : Set F).encard := (Set.encard_univ F).symm
      have hne_univ : (⋃ i ∈ s, bad i) ≠ Set.univ := fun h ↦ by simp [h] at henc
      obtain ⟨t, ht⟩ : ∃ t : F, t ∉ ⋃ i ∈ s, bad i := by
        simpa [Set.eq_univ_iff_forall] using hne_univ
      refine ⟨x + t • y, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · intro hmem
        exact hx (by simpa using (U i).sub_mem hmem ((U i).smul_mem t hyj))
      · exact fun hmem ↦ ht (Set.mem_biUnion his hmem)
    · exact ⟨y, fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hyj
        · exact hy i his⟩

/-- Nonzero version of `Submodule.exists_notMem_of_card_le_enatCard`: in a nontrivial $F$-vector
space $V$, any finite family $(U_i)_{i \in s}$ of proper subspaces with $|s| \le |F|$ in
$\mathbb{N}_\infty$ is avoided by some nonzero vector $v \in V \setminus \{0\}$. -/
theorem exists_ne_zero_notMem_of_card_le_enatCard [Nontrivial V] (s : Finset ι)
    (U : ι → Submodule F V) (hU : ∀ i ∈ s, U i ≠ ⊤) (hcard : (s.card : ℕ∞) ≤ ENat.card F) :
    ∃ v : V, v ≠ 0 ∧ ∀ i ∈ s, v ∉ U i := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨v, hv, fun i hi ↦ by simp at hi⟩
  · obtain ⟨v, hv⟩ := exists_notMem_of_card_le_enatCard s U hU hcard
    refine ⟨v, ?_, hv⟩
    intro hzero
    exact hv i₀ hi₀ (hzero ▸ (U i₀).zero_mem)

/-- Specialization of `Submodule.exists_notMem_of_card_le_enatCard` to an infinite field $F$:
every finite family of proper subspaces of $V$ is avoided by some vector $v \in V$. -/
theorem exists_notMem_of_infinite [Infinite F] (s : Finset ι) (U : ι → Submodule F V)
    (hU : ∀ i ∈ s, U i ≠ ⊤) : ∃ v : V, ∀ i ∈ s, v ∉ U i :=
  exists_notMem_of_card_le_enatCard s U hU (by simp)

/-- Nonzero specialization of `Submodule.exists_ne_zero_notMem_of_card_le_enatCard` to an
infinite field $F$ and nontrivial vector space $V$: every finite family of proper subspaces of $V$
is avoided by some nonzero vector $v \in V \setminus \{0\}$. -/
theorem exists_ne_zero_notMem_of_infinite [Nontrivial V] [Infinite F] (s : Finset ι)
    (U : ι → Submodule F V) (hU : ∀ i ∈ s, U i ≠ ⊤) :
    ∃ v : V, v ≠ 0 ∧ ∀ i ∈ s, v ∉ U i :=
  exists_ne_zero_notMem_of_card_le_enatCard s U hU (by simp)

end Submodule

end SubspaceAvoidance

section GeneralPosition

namespace LinearMap

section DefinitionAndAPI

variable {F V W ι : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

/-- An $F$-linear map $f : V \to W$ is in *general position* with respect to an indexed family of
subspaces $U : \iota \to \mathrm{Submodule}\,F\,V$ if for every $i \in \iota$,
$\dim_F(f(U_i)) = \min(\dim_F U_i, \dim_F W)$. -/
def InGeneralPosition (f : V →ₗ[F] W) (U : ι → Submodule F V) : Prop :=
  ∀ i, Module.finrank F ((U i).map f) = min (Module.finrank F (U i)) (Module.finrank F W)

/-- Unfolding characterization of `LinearMap.InGeneralPosition`. -/
theorem inGeneralPosition_def (f : V →ₗ[F] W) (U : ι → Submodule F V) :
    f.InGeneralPosition U =
      (∀ i, Module.finrank F ((U i).map f) = min (Module.finrank F (U i)) (Module.finrank F W)) :=
  propext Iff.rfl

/-- Characterization of `LinearMap.InGeneralPosition` for implicit linear maps and families. -/
@[simp, grind =]
theorem inGeneralPosition_iff {f : V →ₗ[F] W} {U : ι → Submodule F V} :
    f.InGeneralPosition U ↔
      ∀ i, Module.finrank F ((U i).map f) = min (Module.finrank F (U i)) (Module.finrank F W) :=
  Iff.rfl

/-- Evaluating `f.InGeneralPosition U` at an index $i \in \iota$ yields the dimension identity
$\dim_F(f(U_i)) = \min(\dim_F U_i, \dim_F W)$. -/
theorem InGeneralPosition.apply_finrank {f : V →ₗ[F] W} {U : ι → Submodule F V}
    (hf : f.InGeneralPosition U) (i : ι) :
    Module.finrank F ((U i).map f) = min (Module.finrank F (U i)) (Module.finrank F W) :=
  hf i

/-- When $\dim_F U_i \le \dim_F W$, a general-position map $f$ preserves the dimension of $U_i$:
$\dim_F(f(U_i)) = \dim_F U_i$. -/
theorem InGeneralPosition.finrank_map_eq_of_le {f : V →ₗ[F] W} {U : ι → Submodule F V}
    (hf : f.InGeneralPosition U) {i : ι} (hle : Module.finrank F (U i) ≤ Module.finrank F W) :
    Module.finrank F ((U i).map f) = Module.finrank F (U i) := by
  rw [hf.apply_finrank i, min_eq_left hle]

/-- When $\dim_F W \le \dim_F U_i$, a general-position map $f$ maps $U_i$ onto a subspace of
dimension $\dim_F W$. -/
theorem InGeneralPosition.finrank_map_eq_right {f : V →ₗ[F] W} {U : ι → Submodule F V}
    (hf : f.InGeneralPosition U) {i : ι} (hle : Module.finrank F W ≤ Module.finrank F (U i)) :
    Module.finrank F ((U i).map f) = Module.finrank F W := by
  rw [hf.apply_finrank i, min_eq_right hle]

/-- Any injective $F$-linear map into a finite-dimensional target space $W$ is in general position
with respect to every family of subspaces of $V$. -/
theorem InGeneralPosition.of_injective [FiniteDimensional F W] {f : V →ₗ[F] W}
    (hf : Function.Injective f) (U : ι → Submodule F V) :
    f.InGeneralPosition U := by
  intro i
  have hfin : Module.finrank F ((U i).map f) = Module.finrank F (U i) :=
    ((U i).equivMapOfInjective f hf).symm.finrank_eq
  have hle : Module.finrank F (U i) ≤ Module.finrank F W :=
    (f.comp (U i).subtype).finrank_le_finrank_of_injective (hf.comp (U i).injective_subtype)
  rw [hfin, min_eq_left hle]

/-- Postcomposing a general-position linear map $f : V \to W$ on the left with a linear equivalence
$e : W \simeq_F W'$ preserves general position with respect to $U$. -/
theorem InGeneralPosition.comp_linearEquiv_left {W' : Type*} [AddCommGroup W'] [Module F W']
    {f : V →ₗ[F] W} {U : ι → Submodule F V} (hf : f.InGeneralPosition U) (e : W ≃ₗ[F] W') :
    ((e : W →ₗ[F] W').comp f).InGeneralPosition U := by
  intro i
  rw [Submodule.map_comp, LinearEquiv.finrank_map_eq, e.symm.finrank_eq, hf i]

/-- Precomposing a general-position linear map $f : V \to W$ on the right with a linear equivalence
$e : V' \simeq_F V$ preserves general position with respect to the pulled-back family
$i \mapsto U_i.\mathrm{comap}\,e$. -/
theorem InGeneralPosition.comp_linearEquiv_right {V' : Type*} [AddCommGroup V'] [Module F V']
    {f : V →ₗ[F] W} {U : ι → Submodule F V} (hf : f.InGeneralPosition U) (e : V' ≃ₗ[F] V) :
    (f.comp (e : V' →ₗ[F] V)).InGeneralPosition (fun i ↦ (U i).comap (e : V' →ₗ[F] V)) := by
  intro i
  have hmap : ((U i).comap (e : V' →ₗ[F] V)).map (f.comp (e : V' →ₗ[F] V)) = (U i).map f := by
    rw [Submodule.map_comp, Submodule.map_comap_eq_of_surjective e.surjective]
  have hdim : Module.finrank F ↥((U i).comap (e : V' →ₗ[F] V)) = Module.finrank F (U i) := by
    rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  rw [hmap, hdim, hf i]

/-- Precomposing $f : V \to W$ with an injective linear map $\psi : V' \to V$ yields a map in
general position with $U : \iota \to \mathrm{Submodule}\,F\,V'$ whenever $f$ is in general
position with the pushforward family $i \mapsto (U_i).\mathrm{map}\,\psi$. -/
theorem InGeneralPosition.comp_injective {V' : Type*} [AddCommGroup V'] [Module F V']
    {f : V →ₗ[F] W} {ψ : V' →ₗ[F] V} {U : ι → Submodule F V'}
    (hf : f.InGeneralPosition (fun i ↦ (U i).map ψ)) (hψ : Function.Injective ψ) :
    (f.comp ψ).InGeneralPosition U := by
  intro i
  rw [Submodule.map_comp, hf.apply_finrank i,
    (Submodule.equivMapOfInjective ψ hψ (U i)).finrank_eq]

/-- Postcomposing $f : V \to W$ with an injective linear map $\psi : W \to W'$ into a space of
equal `Module.finrank` preserves general position. -/
theorem InGeneralPosition.comp_injective_left {W' : Type*} [AddCommGroup W'] [Module F W']
    {f : V →ₗ[F] W} {U : ι → Submodule F V} (hf : f.InGeneralPosition U)
    {ψ : W →ₗ[F] W'} (hψ : Function.Injective ψ)
    (hdim : Module.finrank F W' = Module.finrank F W) :
    (ψ.comp f).InGeneralPosition U := by
  intro i
  rw [Submodule.map_comp, ← (Submodule.equivMapOfInjective ψ hψ ((U i).map f)).finrank_eq,
    hf.apply_finrank i, hdim]

/-- Postcomposing $f$ with a linear equivalence $e : W \simeq_F W'$ preserves and reflects general
position with respect to $U$. -/
theorem inGeneralPosition_comp_linearEquiv_left {W' : Type*} [AddCommGroup W'] [Module F W']
    (e : W ≃ₗ[F] W') (f : V →ₗ[F] W) (U : ι → Submodule F V) :
    ((e : W →ₗ[F] W').comp f).InGeneralPosition U ↔ f.InGeneralPosition U := by
  simp only [inGeneralPosition_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Submodule.map_comp, LinearEquiv.finrank_map_eq, e.finrank_eq]

/-- Precomposing $f$ with a linear equivalence $e : V' \simeq_F V$ preserves and reflects general
position when pulling $U$ back along $e$. -/
theorem inGeneralPosition_comp_linearEquiv_right {V' : Type*} [AddCommGroup V'] [Module F V']
    (e : V' ≃ₗ[F] V) (f : V →ₗ[F] W) (U : ι → Submodule F V) :
    (f.comp (e : V' →ₗ[F] V)).InGeneralPosition (fun i ↦ (U i).comap (e : V' →ₗ[F] V)) ↔
      f.InGeneralPosition U := by
  simp only [inGeneralPosition_iff]
  refine forall_congr' fun i ↦ ?_
  have hmap : ((U i).comap (e : V' →ₗ[F] V)).map (f.comp (e : V' →ₗ[F] V)) = (U i).map f := by
    rw [Submodule.map_comp, Submodule.map_comap_eq_of_surjective e.surjective]
  have hfin : Module.finrank F ↥((U i).comap (e : V' →ₗ[F] V)) = Module.finrank F (U i) := by
    rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  rw [hmap, hfin]

/-- Precomposing $f$ with a linear equivalence $e : V' \simeq_F V$ turns general position with $U$
into general position of $f$ with the pushforward family $i \mapsto (U_i).\mathrm{map}\,e$. -/
theorem inGeneralPosition_comp_linearEquiv_right_map {V' : Type*} [AddCommGroup V']
    [Module F V'] (e : V' ≃ₗ[F] V) (f : V →ₗ[F] W) (U : ι → Submodule F V') :
    (f.comp (e : V' →ₗ[F] V)).InGeneralPosition U ↔
      f.InGeneralPosition (fun i ↦ (U i).map (e : V' →ₗ[F] V)) := by
  simp only [inGeneralPosition_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Submodule.map_comp, LinearEquiv.finrank_map_eq]

/-- Precomposing the subspace family $U : \iota \to \mathrm{Submodule}\,F\,V$ with an arbitrary
index map $g : \kappa \to \iota$ preserves general position of $f$. -/
theorem InGeneralPosition.reindex {κ : Type*} {f : V →ₗ[F] W} {U : ι → Submodule F V}
    (hf : f.InGeneralPosition U) (g : κ → ι) :
    f.InGeneralPosition (U ∘ g) :=
  fun j ↦ hf (g j)

/-- Every linear map is vacuously in general position with an empty-indexed family of subspaces. -/
theorem inGeneralPosition_of_isEmpty [IsEmpty ι] (f : V →ₗ[F] W) (U : ι → Submodule F V) :
    f.InGeneralPosition U :=
  fun i ↦ isEmptyElim i

end DefinitionAndAPI

end LinearMap

section GrassmannIntersection

namespace Submodule

variable {F V W : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W]

/-- Grassmann intersection-dimension preservation: if `f : V →ₗ[F] W` from a finite-dimensional
space `V` preserves the dimensions of `A`, `B`, and `A ⊔ B`, then it preserves the dimension of
`A ⊓ B` under `map`. -/
theorem finrank_map_inf_eq_finrank_inf (f : V →ₗ[F] W) {A B : Submodule F V}
    (hA : Module.finrank F ↥(A.map f) = Module.finrank F ↥A)
    (hB : Module.finrank F ↥(B.map f) = Module.finrank F ↥B)
    (hAB : Module.finrank F ↥((A ⊔ B).map f) = Module.finrank F ↥(A ⊔ B)) :
    Module.finrank F ↥(A.map f ⊓ B.map f) = Module.finrank F ↥(A ⊓ B) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq A B
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (A.map f) (B.map f)
  rw [← Submodule.map_sup, hAB, hA, hB] at h2
  omega

/-- If `f : V →ₗ[F] W` from a finite-dimensional space `V` preserves the dimensions of `A`, `B`,
and `A ⊔ B`, then the images `A.map f` and `B.map f` intersect trivially if and only if `A` and
`B` intersect trivially. -/
theorem map_inf_eq_bot_iff_inf_eq_bot (f : V →ₗ[F] W) {A B : Submodule F V}
    (hA : Module.finrank F ↥(A.map f) = Module.finrank F ↥A)
    (hB : Module.finrank F ↥(B.map f) = Module.finrank F ↥B)
    (hAB : Module.finrank F ↥((A ⊔ B).map f) = Module.finrank F ↥(A ⊔ B)) :
    A.map f ⊓ B.map f = ⊥ ↔ A ⊓ B = ⊥ := by
  rw [← Submodule.finrank_eq_zero, ← Submodule.finrank_eq_zero,
    finrank_map_inf_eq_finrank_inf f hA hB hAB]

end Submodule

namespace LinearMap

/-- If `f : V →ₗ[F] W` from a finite-dimensional space `V` is in general position with `U` and
`A, B, A ⊔ B` all appear in `U` with `Module.finrank F ↥(A ⊔ B) ≤ Module.finrank F W`, then `f`
preserves the intersection dimension
`Module.finrank F ↥(A.map f ⊓ B.map f) = Module.finrank F ↥(A ⊓ B)`. -/
theorem InGeneralPosition.finrank_map_inf_eq {F V W ι : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W]
    {f : V →ₗ[F] W} {U : ι → Submodule F V} (hf : f.InGeneralPosition U)
    {i j k : ι} {A B : Submodule F V} (hi : U i = A) (hj : U j = B) (hk : U k = A ⊔ B)
    (hdim : Module.finrank F ↥(A ⊔ B) ≤ Module.finrank F W) :
    Module.finrank F ↥(A.map f ⊓ B.map f) = Module.finrank F ↥(A ⊓ B) := by
  have hA_le : Module.finrank F ↥A ≤ Module.finrank F ↥(A ⊔ B) :=
    Submodule.finrank_mono le_sup_left
  have hB_le : Module.finrank F ↥B ≤ Module.finrank F ↥(A ⊔ B) :=
    Submodule.finrank_mono le_sup_right
  exact Submodule.finrank_map_inf_eq_finrank_inf f
    (hi ▸ hf.finrank_map_eq_of_le (hi.symm ▸ hA_le.trans hdim))
    (hj ▸ hf.finrank_map_eq_of_le (hj.symm ▸ hB_le.trans hdim))
    (hk ▸ hf.finrank_map_eq_of_le (hk.symm ▸ hdim))

end LinearMap

end GrassmannIntersection

namespace LinearMap

section Existence

private lemma exists_inGeneralPosition_of_sub_eq
    {F W ι : Type*} [Field F] [AddCommGroup W] [Module F W] [FiniteDimensional F W] [Fintype ι] :
    ∀ (k : ℕ) (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (U : ι → Submodule F V),
      Module.finrank F V - Module.finrank F W = k →
      (k = 0 ∨ (Fintype.card ι : ℕ∞) ≤ ENat.card F) →
      ∃ f : V →ₗ[F] W, f.InGeneralPosition U := by
  intro k
  induction k with
  | zero =>
    intro V _ _ _ U hdiff _
    have hle : Module.finrank F V ≤ Module.finrank F W := Nat.sub_eq_zero_iff_le.mp hdiff
    let bV := Module.finBasis F V
    let bW := Module.finBasis F W
    let f : V →ₗ[F] W := bV.constr F (fun i ↦ bW (Fin.castLE hle i))
    have hf : Function.Injective f :=
      bV.injective_constr_of_linearIndependent
        (bW.linearIndependent.comp _ (Fin.castLE_injective hle))
    exact ⟨f, InGeneralPosition.of_injective hf U⟩
  | succ k ih =>
    intro V _ _ _ U hdiff hcard
    have hcard_le : (Fintype.card ι : ℕ∞) ≤ ENat.card F :=
      hcard.resolve_left (Nat.succ_ne_zero k)
    have hlt_VW : Module.finrank F W < Module.finrank F V := Nat.lt_of_sub_eq_succ hdiff
    have hV_nontriv : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (by omega)
    let s : Finset ι := Finset.univ.filter (fun i ↦ Module.finrank F (U i) ≤ Module.finrank F W)
    have hs_top : ∀ i ∈ s, U i ≠ ⊤ := fun i hi htop ↦ by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [htop, finrank_top] at hi
      omega
    have hs_card : (s.card : ℕ∞) ≤ ENat.card F := by
      have hle_univ : s.card ≤ Fintype.card ι := by
        simpa [Finset.card_univ] using Finset.card_filter_le Finset.univ _
      exact (Nat.cast_le.mpr hle_univ).trans hcard_le
    obtain ⟨v, hv0, hvU⟩ := Submodule.exists_ne_zero_notMem_of_card_le_enatCard s U hs_top hs_card
    let L : Submodule F V := F ∙ v
    let q : V →ₗ[F] (V ⧸ L) := L.mkQ
    have hL_dim : Module.finrank F L = 1 := finrank_span_singleton hv0
    have hq_dim : Module.finrank F (V ⧸ L) + 1 = Module.finrank F V := by
      simpa [hL_dim] using Submodule.finrank_quotient_add_finrank L
    have hq_diff : Module.finrank F (V ⧸ L) - Module.finrank F W = k := by omega
    let U' : ι → Submodule F (V ⧸ L) := fun i ↦ (U i).map q
    obtain ⟨g, hg⟩ := ih (V ⧸ L) U' hq_diff (Or.inr hcard_le)
    refine ⟨g.comp q, fun i ↦ ?_⟩
    rw [Submodule.map_comp, hg i]
    let φ : U i →ₗ[F] (V ⧸ L) := q.comp (U i).subtype
    have hrange_φ : LinearMap.range φ = U' i := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    have hker_φ : Module.finrank F (LinearMap.ker φ) = Module.finrank F ↥(U i ⊓ L) := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ, ← Submodule.finrank_map_subtype_eq,
        Submodule.map_comap_subtype]
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange_φ, hker_φ] at hrn
    by_cases hi : Module.finrank F (U i) ≤ Module.finrank F W
    · have his : i ∈ s := by simpa [s] using hi
      have hdisj : Disjoint (U i) L := Submodule.disjoint_span_singleton_of_notMem (hvU i his)
      have hinf_dim : Module.finrank F ↥(U i ⊓ L) = 0 := by simp [hdisj.eq_bot]
      have hU'_dim : Module.finrank F (U' i) = Module.finrank F (U i) := by omega
      exact congrArg (min · (Module.finrank F W)) hU'_dim
    · have hinf_le : Module.finrank F ↥(U i ⊓ L) ≤ 1 := by
        simpa [hL_dim] using Submodule.finrank_mono (inf_le_right : U i ⊓ L ≤ L)
      have hW_le_U' : Module.finrank F W ≤ Module.finrank F (U' i) := by omega
      have hW_le_U : Module.finrank F W ≤ Module.finrank F (U i) := by omega
      change min (Module.finrank F (U' i)) (Module.finrank F W) = _
      rw [min_eq_right hW_le_U', min_eq_right hW_le_U]

/-- **Sharp existence of general-position linear maps**: for finite-dimensional $F$-vector spaces
$V, W$ and a finite index type $\iota$, if $\dim_F V \le \dim_F W$ or $|\iota| \le |F|$ in
$\mathbb{N}_\infty$, then there exists an $F$-linear map $f : V \to W$ in general position with
respect to $U : \iota \to \mathrm{Submodule}\,F\,V$. -/
theorem exists_inGeneralPosition_of_le_enatCard {F V W ι : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    [Fintype ι] (U : ι → Submodule F V)
    (hcard : Module.finrank F V ≤ Module.finrank F W ∨ (Fintype.card ι : ℕ∞) ≤ ENat.card F) :
    ∃ f : V →ₗ[F] W, f.InGeneralPosition U := by
  refine exists_inGeneralPosition_of_sub_eq
    (Module.finrank F V - Module.finrank F W) V U rfl ?_
  rcases hcard with hle | hle
  · exact Or.inl (Nat.sub_eq_zero_of_le hle)
  · exact Or.inr hle

/-- **Babai--Frankl product bound for general-position linear maps**: if
$(\dim_F V - \dim_F W)_+ \cdot (|\iota| + 1) < |F|$ in $\mathbb{N}_\infty$, then there exists
an $F$-linear map $f : V \to W$ in general position with respect to $U$. -/
theorem exists_inGeneralPosition_of_mul_lt_enatCard {F V W ι : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    [Fintype ι] (U : ι → Submodule F V)
    (hmul : (((Module.finrank F V - Module.finrank F W) *
      (Fintype.card ι + 1) : ℕ) : ℕ∞) < ENat.card F) :
    ∃ f : V →ₗ[F] W, f.InGeneralPosition U := by
  refine exists_inGeneralPosition_of_le_enatCard U ?_
  rcases le_or_gt (Module.finrank F V) (Module.finrank F W) with hle | hlt
  · exact Or.inl hle
  · refine Or.inr ?_
    have hpos : 0 < Module.finrank F V - Module.finrank F W := Nat.sub_pos_of_lt hlt
    have hle_prod : Fintype.card ι ≤
        (Module.finrank F V - Module.finrank F W) * (Fintype.card ι + 1) :=
      (Nat.le_succ _).trans (by simpa using Nat.mul_le_mul_right (Fintype.card ι + 1) hpos)
    exact (Nat.cast_le (α := ℕ∞).mpr hle_prod).trans hmul.le

/-- **Infinite-field existence of general-position linear maps**: over any infinite field $F$,
for finite-dimensional $F$-vector spaces $V, W$ and any finite family $U : \iota \to
\mathrm{Submodule}\,F\,V$, there unconditionally exists an $F$-linear map $f : V \to W$ in general
position with respect to $U$. -/
theorem exists_inGeneralPosition_of_infinite {F V W ι : Type*} [Field F] [Infinite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    [Finite ι] (U : ι → Submodule F V) :
    ∃ f : V →ₗ[F] W, f.InGeneralPosition U := by
  cases nonempty_fintype ι
  exact exists_inGeneralPosition_of_le_enatCard U (Or.inr (by simp))

end Existence

section Witnesses

private lemma linearIndependent_pair_of_minor {F : Type*} [Field F] {n : ℕ}
    (j₀ j₁ : Fin n) {u v : Fin n → F} (hdet : u j₀ * v j₁ - u j₁ * v j₀ ≠ 0) :
    LinearIndependent F ![u, v] := by
  let p : (Fin n → F) →ₗ[F] (Fin 2 → F) :=
    { toFun := fun x ↦ ![x j₀, x j₁]
      map_add' := fun x y ↦ by ext k; fin_cases k <;> simp
      map_smul' := fun c x ↦ by ext k; fin_cases k <;> simp }
  have hp (x : Fin n → F) : p x = ![x j₀, x j₁] := rfl
  have hli : LinearIndependent F ![p u, p v] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congr_fun hg 0; have h1 := congr_fun hg 1
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
    have hga : g 0 * (u j₀ * v j₁ - u j₁ * v j₀) = 0 := by
      calc g 0 * (u j₀ * v j₁ - u j₁ * v j₀)
          = (g 0 * u j₀ + g 1 * v j₀) * v j₁ - (g 0 * u j₁ + g 1 * v j₁) * v j₀ := by ring
        _ = 0 := by rw [h0, h1]; ring
    have hgb : g 1 * (u j₀ * v j₁ - u j₁ * v j₀) = 0 := by
      calc g 1 * (u j₀ * v j₁ - u j₁ * v j₀)
          = u j₀ * (g 0 * u j₁ + g 1 * v j₁) - u j₁ * (g 0 * u j₀ + g 1 * v j₀) := by ring
        _ = 0 := by rw [h0, h1]; ring
    fin_cases i
    · exact (mul_eq_zero.mp hga).resolve_right hdet
    · exact (mul_eq_zero.mp hgb).resolve_right hdet
  have hcomp : p ∘ ![u, v] = ![p u, p v] := by ext k; fin_cases k <;> rfl
  rw [← hcomp] at hli
  exact LinearIndependent.of_comp p hli

private lemma finrank_span_pair_of_minor {F : Type*} [Field F] {n : ℕ}
    (j₀ j₁ : Fin n) (u v : Fin n → F) (hdet : u j₀ * v j₁ - u j₁ * v j₀ ≠ 0) :
    Module.finrank F (Submodule.span F (Set.range ![u, v])) = 2 := by
  simpa using finrank_span_eq_card (linearIndependent_pair_of_minor j₀ j₁ hdet)

/-- Positive boundary witness over $\mathbb{F}_3$: inside $\mathbb{F}_3^3$, there exist three
pairwise distinct nontrivial subspaces (of dimensions $1, 2, 2$) and an explicit
$\mathbb{F}_3$-linear map $\mathbb{F}_3^3 \to \mathbb{F}_3^2$ in general position with respect to
all three, realizing the threshold $|\iota| = 3 = |\mathbb{F}_3|$. -/
theorem exists_inGeneralPosition_zmod_three :
    ∃ U : Fin 3 → Submodule (ZMod 3) (Fin 3 → ZMod 3),
      (∀ i, U i ≠ ⊥ ∧ U i ≠ ⊤) ∧ Pairwise (fun i j ↦ U i ≠ U j) ∧
        ∃ f : (Fin 3 → ZMod 3) →ₗ[ZMod 3] (Fin 2 → ZMod 3), f.InGeneralPosition U := by
  let e₀ : Fin 3 → ZMod 3 := ![1, 0, 0]
  let e₁ : Fin 3 → ZMod 3 := ![0, 1, 0]
  let e₂ : Fin 3 → ZMod 3 := ![0, 0, 1]
  let w₁ : Fin 3 → ZMod 3 := ![1, 1, 0]
  let w₂ : Fin 3 → ZMod 3 := ![0, 1, 1]
  let U₀ : Submodule (ZMod 3) (Fin 3 → ZMod 3) := Submodule.span (ZMod 3) {e₀}
  let U₁ : Submodule (ZMod 3) (Fin 3 → ZMod 3) := Submodule.span (ZMod 3) (Set.range ![e₁, e₂])
  let U₂ : Submodule (ZMod 3) (Fin 3 → ZMod 3) := Submodule.span (ZMod 3) (Set.range ![w₁, w₂])
  let U : Fin 3 → Submodule (ZMod 3) (Fin 3 → ZMod 3) := ![U₀, U₁, U₂]
  have hd₀ : Module.finrank (ZMod 3) U₀ = 1 :=
    finrank_span_singleton (fun h ↦ by have h0 := congr_fun h 0; simp [e₀] at h0)
  have hd₁ : Module.finrank (ZMod 3) U₁ = 2 :=
    finrank_span_pair_of_minor 1 2 e₁ e₂ (by simp [e₁, e₂])
  have hd₂ : Module.finrank (ZMod 3) U₂ = 2 :=
    finrank_span_pair_of_minor 0 1 w₁ w₂ (by simp [w₁, w₂])
  have hne_12 : U₁ ≠ U₂ := by
    let φ : (Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
      { toFun := fun x ↦ x 0 - x 1 + x 2
        map_add' := fun x y ↦ by simp; ring
        map_smul' := fun c x ↦ by simp; ring }
    have hle : U₂ ≤ LinearMap.ker φ :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ by fin_cases i <;> simp [φ, w₁, w₂])
    intro heq
    have he₁ : e₁ ∈ U₁ := Submodule.subset_span ⟨0, rfl⟩
    rw [heq] at he₁
    have hzero := hle he₁
    simp [φ, e₁] at hzero
  let f : (Fin 3 → ZMod 3) →ₗ[ZMod 3] (Fin 2 → ZMod 3) :=
    { toFun := fun x ↦ ![x 0 - x 2, x 1 - x 2]
      map_add' := fun x y ↦ by ext k; fin_cases k <;> simp <;> ring
      map_smul' := fun c x ↦ by ext k; fin_cases k <;> simp <;> ring }
  have hnt (S : Submodule (ZMod 3) (Fin 3 → ZMod 3))
      (hS : Module.finrank (ZMod 3) S = 1 ∨ Module.finrank (ZMod 3) S = 2) : S ≠ ⊥ ∧ S ≠ ⊤ := by
    have htop : Module.finrank (ZMod 3) (⊤ : Submodule (ZMod 3) (Fin 3 → ZMod 3)) = 3 := by simp
    let rk : Submodule (ZMod 3) (Fin 3 → ZMod 3) → ℕ := fun T ↦ Module.finrank (ZMod 3) T
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have d := congrArg rk h; simp only [rk, finrank_bot] at d; omega
    · have d := congrArg rk h; simp only [rk, htop] at d; omega
  have hW : Module.finrank (ZMod 3) (Fin 2 → ZMod 3) = 2 := by simp
  have hpair_map (u v : Fin 3 → ZMod 3) (hdet : (f u) 0 * (f v) 1 - (f u) 1 * (f v) 0 ≠ 0) :
      Module.finrank (ZMod 3) ((Submodule.span (ZMod 3) (Set.range ![u, v])).map f) = 2 := by
    have hmap : (Submodule.span (ZMod 3) (Set.range ![u, v])).map f =
        Submodule.span (ZMod 3) (Set.range ![f u, f v]) := by
      rw [Submodule.map_span, ← Set.range_comp]
      have hc : f ∘ ![u, v] = ![f u, f v] := by ext k; fin_cases k <;> rfl
      rw [hc]
    rw [hmap, finrank_span_pair_of_minor 0 1 (f u) (f v) hdet]
  have hg0 : Module.finrank (ZMod 3) (U₀.map f) =
      min (Module.finrank (ZMod 3) U₀) (Module.finrank (ZMod 3) (Fin 2 → ZMod 3)) := by
    have hmap0 : U₀.map f = Submodule.span (ZMod 3) {f e₀} := by simp [U₀, Submodule.map_span]
    have hfe₀ : f e₀ ≠ 0 := fun h ↦ by have h0 := congr_fun h 0; simp [f, e₀] at h0
    rw [hmap0, finrank_span_singleton hfe₀, hd₀, hW]; decide
  have hg1 : Module.finrank (ZMod 3) (U₁.map f) =
      min (Module.finrank (ZMod 3) U₁) (Module.finrank (ZMod 3) (Fin 2 → ZMod 3)) := by
    rw [hpair_map e₁ e₂ (by simp [f, e₁, e₂]), hd₁, hW]; decide
  have hg2 : Module.finrank (ZMod 3) (U₂.map f) =
      min (Module.finrank (ZMod 3) U₂) (Module.finrank (ZMod 3) (Fin 2 → ZMod 3)) := by
    rw [hpair_map w₁ w₂ (by simp [f, w₁, w₂]), hd₂, hW]; decide
  refine ⟨U, fun i ↦ ?_, fun i j hij ↦ ?_, f, fun i ↦ ?_⟩
  · fin_cases i <;> [exact hnt U₀ (.inl hd₀); exact hnt U₁ (.inr hd₁); exact hnt U₂ (.inr hd₂)]
  · have hneq_dim (S T : Submodule (ZMod 3) (Fin 3 → ZMod 3))
        (hne : Module.finrank (ZMod 3) S ≠ Module.finrank (ZMod 3) T) : S ≠ T := fun h ↦
      hne (congrArg (fun X : Submodule (ZMod 3) (Fin 3 → ZMod 3) ↦ Module.finrank (ZMod 3) X) h)
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals first | exact hne_12 | exact hne_12.symm |
      (dsimp [U]; exact hneq_dim _ _ (by simp only [hd₀, hd₁, hd₂]; decide))
  · fin_cases i <;> [exact hg0; exact hg1; exact hg2]

/-- Sharpness counterexample over $\mathbb{F}_2$: inside $\mathbb{F}_2^2$, the three pairwise
distinct $1$-dimensional subspaces (so $3 > 2 = |\mathbb{F}_2|$) cover $\mathbb{F}_2^2$, and no
$\mathbb{F}_2$-linear map $\mathbb{F}_2^2 \to \mathbb{F}_2^1$ is in general position with respect
to all three. -/
theorem exists_not_exists_inGeneralPosition_zmod_two :
    ∃ U : Fin 3 → Submodule (ZMod 2) (Fin 2 → ZMod 2),
      (∀ i, Module.finrank (ZMod 2) (U i) = 1) ∧ (∀ i, U i ≠ ⊤) ∧
      Pairwise (fun i j ↦ U i ≠ U j) ∧ (∀ v : Fin 2 → ZMod 2, ∃ i, v ∈ U i) ∧
      ¬ ∃ f : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 1 → ZMod 2), f.InGeneralPosition U := by
  let v₀ : Fin 2 → ZMod 2 := ![1, 0]
  let v₁ : Fin 2 → ZMod 2 := ![0, 1]
  let v₂ : Fin 2 → ZMod 2 := ![1, 1]
  let U : Fin 3 → Submodule (ZMod 2) (Fin 2 → ZMod 2) :=
    ![Submodule.span (ZMod 2) {v₀}, Submodule.span (ZMod 2) {v₁}, Submodule.span (ZMod 2) {v₂}]
  have hdim : ∀ i, Module.finrank (ZMod 2) (U i) = 1 := fun i ↦ by
    fin_cases i
    · exact finrank_span_singleton (fun h ↦ by have h0 := congr_fun h 0; simp [v₀] at h0)
    · exact finrank_span_singleton (fun h ↦ by have h1 := congr_fun h 1; simp [v₁] at h1)
    · exact finrank_span_singleton (fun h ↦ by have h0 := congr_fun h 0; simp [v₂] at h0)
  have hneq_span {a b : Fin 2 → ZMod 2} (hb : b ≠ 0) (hab : a ≠ b) :
      Submodule.span (ZMod 2) {a} ≠ Submodule.span (ZMod 2) {b} := fun heq ↦ by
    have hbmem : b ∈ Submodule.span (ZMod 2) {a} :=
      heq ▸ Submodule.subset_span (Set.mem_singleton b)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hbmem
    have hc0 : c ≠ 0 := fun hz ↦ hb (by simpa [hz] using hc.symm)
    have hc1 : c = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) c hc0
    exact hab (by simpa [hc1] using hc)
  refine ⟨U, hdim, fun i htop ↦ ?_, fun i j hij ↦ ?_, fun v ↦ ?_, ?_⟩
  · have := hdim i; rw [htop, finrank_top, Module.finrank_fin_fun] at this; omega
  · fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals exact hneq_span (by decide) (by decide)
  · have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hz2 (v 0) with h0 | h0 <;> rcases hz2 (v 1) with h1 | h1
    · refine ⟨0, ?_⟩; have hv : v = 0 := by ext k; fin_cases k <;> simp [h0, h1]
      exact hv ▸ (U 0).zero_mem
    · refine ⟨1, Submodule.mem_span_singleton.mpr ⟨1, by ext k; fin_cases k <;> simp [v₁, h0, h1]⟩⟩
    · refine ⟨0, Submodule.mem_span_singleton.mpr ⟨1, by ext k; fin_cases k <;> simp [v₀, h0, h1]⟩⟩
    · refine ⟨2, Submodule.mem_span_singleton.mpr ⟨1, by ext k; fin_cases k <;> simp [v₂, h0, h1]⟩⟩
  · rintro ⟨f, hf⟩
    have hW : Module.finrank (ZMod 2) (Fin 1 → ZMod 2) = 1 := by simp
    have hne (i : Fin 3) (v : Fin 2 → ZMod 2) (hUi : U i = Submodule.span (ZMod 2) {v}) :
        f v ≠ 0 := fun hfv ↦ by
      have hi := hf i
      rw [hdim i, hW, min_self] at hi
      have hbot : (U i).map f = ⊥ := by simp [hUi, Submodule.map_span, hfv]
      rw [hbot, finrank_bot] at hi; omega
    have hval1 : ∀ y : Fin 1 → ZMod 2, y ≠ 0 → y = fun _ ↦ 1 := fun y hy ↦ by
      have hy0 : y 0 ≠ 0 := fun h ↦ hy (by ext k; fin_cases k; exact h)
      ext k; fin_cases k; exact (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) (y 0) hy0
    have hf0 : f v₀ = fun _ ↦ 1 := hval1 (f v₀) (hne 0 v₀ rfl)
    have hf1 : f v₁ = fun _ ↦ 1 := hval1 (f v₁) (hne 1 v₁ rfl)
    have hv2 : v₂ = v₀ + v₁ := by ext k; fin_cases k <;> simp [v₀, v₁, v₂]
    have hsum : f v₂ = 0 := by rw [hv2, map_add, hf0, hf1]; ext k; fin_cases k; decide
    exact hne 2 v₂ rfl hsum

end Witnesses

end LinearMap

end GeneralPosition
