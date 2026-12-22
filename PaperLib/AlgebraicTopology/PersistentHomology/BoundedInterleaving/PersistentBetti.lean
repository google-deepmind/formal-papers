module

public import PaperLib.AlgebraicTopology.PersistentHomology.RankInvariant
public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration

/-!
# Persistent Image Submodules and Persistent Betti Numbers

This module develops persistent image submodules `CategoryTheory.persistentSubmodule` and persistent
Betti numbers `CategoryTheory.persistentBetti` of persistence modules `M : P ⥤ ModuleCat.{w} R`,
bridges them to the cardinal rank invariant `CategoryTheory.rankInvariant`, proves birth- and
death-parameter monotonicity over division rings, and specializes these constructions to degree-`k`
simplicial persistent homology diagrams over `ZMod 2` on `PreAbstractSimplicialComplex` together
with exact evaluation on `vertexThresholdDiagram`.

## Main declarations

- `CategoryTheory.persistentSubmodule`, `CategoryTheory.persistentBetti`: persistent image
  submodules `im(M(a ≤ b)) ≤ M(b)` and persistent Betti numbers `finrank_R M^{a, b}`, bridged to
  `CategoryTheory.rankInvariant` (`cast_persistentBetti_eq_rankInvariant`,
  `cast_persistentBetti_eq_rankInvariant_of_finiteDimensional`) and proved monotone over division
  rings (`persistentBetti_mono_left`, `persistentBetti_mono_right`, `persistentBetti_mono`).
- `PreAbstractSimplicialComplex.persistentHomologySubmodule`,
  `PreAbstractSimplicialComplex.persistentSimplicialBetti`: degree-`k` persistent simplicial
  homology groups and persistent Betti numbers over `ZMod 2`, unconditional monotonicity on
  finite-face precomplexes, and exact evaluation on `vertexThresholdDiagram`.

## References

* Shiquan Ren, *Differential calculus for free algebra and constrained homology*,
  arXiv:2309.06063 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory PaperLib.CategoryTheory

universe w v u

/-! ### Persistent image submodules and persistent Betti numbers -/

namespace CategoryTheory

section PersistentSubmoduleAndBetti

variable {P : Type v} [Preorder P]

section Ring

variable {R : Type u} [Ring R]

/-- Persistent image submodule `M^{a, b} := im(M(a ≤ b)) ≤ M(b)` of a persistence module
`M : P ⥤ ModuleCat.{w} R` at `a ≤ b` in `P`. -/
def persistentSubmodule (M : P ⥤ ModuleCat.{w} R) {a b : P} (hab : a ≤ b) :
    Submodule R (M.obj b) :=
  LinearMap.range (M.map (homOfLE hab)).hom

/-- Definitional unfolding of `CategoryTheory.persistentSubmodule`. -/
lemma persistentSubmodule_def (M : P ⥤ ModuleCat.{w} R) {a b : P} (hab : a ≤ b) :
    persistentSubmodule M hab = LinearMap.range (M.map (homOfLE hab)).hom := rfl

/-- Membership characterization for `CategoryTheory.persistentSubmodule`. -/
@[simp, grind =] lemma mem_persistentSubmodule_iff {M : P ⥤ ModuleCat.{w} R} {a b : P}
    {hab : a ≤ b} {y : M.obj b} :
    y ∈ persistentSubmodule M hab ↔ ∃ x : M.obj a, (M.map (homOfLE hab)).hom x = y :=
  LinearMap.mem_range

/-- Persistent Betti number `β^{a, b}(M) := finrank_R M^{a, b}` of `M : P ⥤ ModuleCat.{w} R`. -/
noncomputable def persistentBetti (M : P ⥤ ModuleCat.{w} R) {a b : P} (hab : a ≤ b) : ℕ :=
  Module.finrank R (persistentSubmodule M hab)

/-- Definitional unfolding of `CategoryTheory.persistentBetti`. -/
lemma persistentBetti_def (M : P ⥤ ModuleCat.{w} R) {a b : P} (hab : a ≤ b) :
    persistentBetti M hab = Module.finrank R (persistentSubmodule M hab) := rfl

/-- Over a ring `R` satisfying `StrongRankCondition R` when `persistentSubmodule M hab` is
finitely generated over `R`, `(persistentBetti M hab : Cardinal)` coincides with
`rankInvariant M hab`. -/
theorem cast_persistentBetti_eq_rankInvariant [StrongRankCondition R]
    (M : P ⥤ ModuleCat.{u} R) {a b : P} (hab : a ≤ b)
    [Module.Finite R (persistentSubmodule M hab)] :
    (persistentBetti M hab : Cardinal) = rankInvariant M hab := by
  rw [persistentBetti_def, Module.finrank_eq_rank R (persistentSubmodule M hab),
    persistentSubmodule_def, rankInvariant_def]

/-- Diagonal specialization: `persistentSubmodule M (le_refl a) = ⊤`. -/
@[simp] theorem persistentSubmodule_self (M : P ⥤ ModuleCat.{w} R) (a : P) :
    persistentSubmodule M (le_refl a) = ⊤ := by
  rw [persistentSubmodule_def, Subsingleton.elim (homOfLE (le_refl a)) (𝟙 a), M.map_id,
    ModuleCat.hom_id, LinearMap.range_id]

/-- Diagonal specialization: `persistentBetti M (le_refl a) = Module.finrank R (M.obj a)`. -/
@[simp] theorem persistentBetti_self (M : P ⥤ ModuleCat.{w} R) (a : P) :
    persistentBetti M (le_refl a) = Module.finrank R (M.obj a) := by
  rw [persistentBetti_def, persistentSubmodule_self, finrank_top]

/-- Birth-parameter submodule inclusion for `a' ≤ a ≤ b`. -/
theorem persistentSubmodule_mono_left (M : P ⥤ ModuleCat.{w} R) {a' a b : P}
    (ha'a : a' ≤ a) (hab : a ≤ b) :
    persistentSubmodule M (ha'a.trans hab) ≤ persistentSubmodule M hab := by
  rintro _ ⟨x, rfl⟩
  have hmor : homOfLE (ha'a.trans hab) = homOfLE ha'a ≫ homOfLE hab := Subsingleton.elim _ _
  rw [hmor, M.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact ⟨(M.map (homOfLE ha'a)).hom x, rfl⟩

/-- Death-parameter pushforward identity for `a ≤ b ≤ b'`. -/
theorem map_persistentSubmodule (M : P ⥤ ModuleCat.{w} R) {a b b' : P}
    (hab : a ≤ b) (hbb' : b ≤ b') :
    (persistentSubmodule M hab).map (M.map (homOfLE hbb')).hom =
      persistentSubmodule M (hab.trans hbb') := by
  have hmor : homOfLE (hab.trans hbb') = homOfLE hab ≫ homOfLE hbb' := Subsingleton.elim _ _
  rw [persistentSubmodule_def, persistentSubmodule_def, ← LinearMap.range_comp, hmor, M.map_comp,
    ModuleCat.hom_comp]

end Ring

section DivisionRing

variable {D : Type u} [DivisionRing D]

/-- Over a division ring `D`, when `M.obj b` is finite-dimensional, `(persistentBetti M hab :
Cardinal)` equals `rankInvariant M hab`. -/
theorem cast_persistentBetti_eq_rankInvariant_of_finiteDimensional
    (M : P ⥤ ModuleCat.{u} D) {a b : P} (hab : a ≤ b) [FiniteDimensional D (M.obj b)] :
    (persistentBetti M hab : Cardinal) = rankInvariant M hab :=
  cast_persistentBetti_eq_rankInvariant M hab

/-- Birth-parameter monotonicity of persistent Betti numbers over `D` when `M.obj b` is
finite-dimensional. -/
theorem persistentBetti_mono_left (M : P ⥤ ModuleCat.{w} D) {a' a b : P}
    (ha'a : a' ≤ a) (hab : a ≤ b) [FiniteDimensional D (M.obj b)] :
    persistentBetti M (ha'a.trans hab) ≤ persistentBetti M hab :=
  Submodule.finrank_mono (persistentSubmodule_mono_left M ha'a hab)

/-- Death-parameter monotonicity of persistent Betti numbers over `D` when `M.obj b` is
finite-dimensional. -/
theorem persistentBetti_mono_right (M : P ⥤ ModuleCat.{w} D) {a b b' : P}
    (hab : a ≤ b) (hbb' : b ≤ b') [FiniteDimensional D (M.obj b)] :
    persistentBetti M (hab.trans hbb') ≤ persistentBetti M hab := by
  rw [persistentBetti_def, persistentBetti_def, ← map_persistentSubmodule M hab hbb']
  exact Submodule.finrank_map_le (M.map (homOfLE hbb')).hom (persistentSubmodule M hab)

/-- Nested-interval monotonicity of persistent Betti numbers over `D` for `a' ≤ a ≤ b ≤ b'` when
`M.obj b` is finite-dimensional. -/
theorem persistentBetti_mono (M : P ⥤ ModuleCat.{w} D) {a' a b b' : P}
    (ha'a : a' ≤ a) (hab : a ≤ b) (hbb' : b ≤ b') [FiniteDimensional D (M.obj b)] :
    persistentBetti M (ha'a.trans (hab.trans hbb')) ≤ persistentBetti M hab :=
  (persistentBetti_mono_right M (ha'a.trans hab) hbb').trans
    (persistentBetti_mono_left M ha'a hab)

end DivisionRing

end PersistentSubmoduleAndBetti

end CategoryTheory

/-! ### Simplicial persistent homology groups and persistent Betti numbers -/

namespace PreAbstractSimplicialComplex

section SimplicialPersistentBetti

variable {V : Type u} {P : Type*} [Preorder P]

/-- Degree-`k` persistent simplicial homology group `H_k^{a, b}(K, w)` over `ZMod 2`. -/
noncomputable def persistentHomologySubmodule (K : PreAbstractSimplicialComplex V)
    {w : Finset V → P} (hw : K.IsFaceMonotone w) (k : ℕ) {a b : P} (hab : a ≤ b) :
    Submodule (ZMod 2) ((K.persistentHomologyDiagram hw k).obj b) :=
  CategoryTheory.persistentSubmodule (K.persistentHomologyDiagram hw k) hab

/-- Definitional unfolding of `PreAbstractSimplicialComplex.persistentHomologySubmodule`. -/
lemma persistentHomologySubmodule_def (K : PreAbstractSimplicialComplex V)
    {w : Finset V → P} (hw : K.IsFaceMonotone w) (k : ℕ) {a b : P} (hab : a ≤ b) :
    K.persistentHomologySubmodule hw k hab =
      CategoryTheory.persistentSubmodule (K.persistentHomologyDiagram hw k) hab := rfl

/-- Membership characterization for `PreAbstractSimplicialComplex.persistentHomologySubmodule`. -/
@[simp, grind =] lemma mem_persistentHomologySubmodule_iff {K : PreAbstractSimplicialComplex V}
    {w : Finset V → P} {hw : K.IsFaceMonotone w} {k : ℕ} {a b : P} {hab : a ≤ b}
    {y : (K.persistentHomologyDiagram hw k).obj b} :
    y ∈ K.persistentHomologySubmodule hw k hab ↔
      ∃ x : (K.persistentHomologyDiagram hw k).obj a,
        ((K.persistentHomologyDiagram hw k).map (homOfLE hab)).hom x = y := by
  rw [persistentHomologySubmodule_def, CategoryTheory.mem_persistentSubmodule_iff]

/-- Degree-`k` persistent simplicial Betti number `β_k^{a, b}(K, w)` over `ZMod 2`. -/
noncomputable def persistentSimplicialBetti (K : PreAbstractSimplicialComplex V)
    {w : Finset V → P} (hw : K.IsFaceMonotone w) (k : ℕ) {a b : P} (hab : a ≤ b) : ℕ :=
  CategoryTheory.persistentBetti (K.persistentHomologyDiagram hw k) hab

/-- Definitional unfolding of `PreAbstractSimplicialComplex.persistentSimplicialBetti`. -/
lemma persistentSimplicialBetti_def (K : PreAbstractSimplicialComplex V)
    {w : Finset V → P} (hw : K.IsFaceMonotone w) (k : ℕ) {a b : P} (hab : a ≤ b) :
    K.persistentSimplicialBetti hw k hab =
      CategoryTheory.persistentBetti (K.persistentHomologyDiagram hw k) hab := rfl

/-- Diagonal specialization: `K.persistentHomologySubmodule hw k (le_refl a) = ⊤`. -/
@[simp] theorem persistentHomologySubmodule_self (K : PreAbstractSimplicialComplex V)
    {w : Finset V → P} (hw : K.IsFaceMonotone w) (k : ℕ) (a : P) :
    K.persistentHomologySubmodule hw k (le_refl a) = ⊤ :=
  CategoryTheory.persistentSubmodule_self (K.persistentHomologyDiagram hw k) a

/-- Diagonal specialization of `persistentSimplicialBetti`. -/
@[simp] theorem persistentSimplicialBetti_self (K : PreAbstractSimplicialComplex V)
    {w : Finset V → P} (hw : K.IsFaceMonotone w) (k : ℕ) (a : P) :
    K.persistentSimplicialBetti hw k (le_refl a) =
      Module.finrank (ZMod 2) ((zmodTwoHomologyFunctor V k).obj (K.weightSublevel hw a)) := by
  rw [persistentSimplicialBetti_def, CategoryTheory.persistentBetti_self,
    persistentHomologyDiagram_obj]

/-- Birth-parameter monotonicity of `persistentHomologySubmodule` for `a' ≤ a ≤ b`. -/
theorem persistentHomologySubmodule_mono_left (K : PreAbstractSimplicialComplex V)
    {w : Finset V → P} (hw : K.IsFaceMonotone w) (k : ℕ) {a' a b : P}
    (ha'a : a' ≤ a) (hab : a ≤ b) :
    K.persistentHomologySubmodule hw k (ha'a.trans hab) ≤
      K.persistentHomologySubmodule hw k hab :=
  CategoryTheory.persistentSubmodule_mono_left (K.persistentHomologyDiagram hw k) ha'a hab

/-- Death-parameter pushforward of `persistentHomologySubmodule` for `a ≤ b ≤ b'`. -/
theorem map_persistentHomologySubmodule (K : PreAbstractSimplicialComplex V)
    {w : Finset V → P} (hw : K.IsFaceMonotone w) (k : ℕ) {a b b' : P}
    (hab : a ≤ b) (hbb' : b ≤ b') :
    (K.persistentHomologySubmodule hw k hab).map
        ((K.persistentHomologyDiagram hw k).map (homOfLE hbb')).hom =
      K.persistentHomologySubmodule hw k (hab.trans hbb') :=
  CategoryTheory.map_persistentSubmodule (K.persistentHomologyDiagram hw k) hab hbb'

/-- Unconditional birth-parameter monotonicity of `persistentSimplicialBetti` when `K.faces` is
finite. -/
theorem persistentSimplicialBetti_mono_left {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) {w : Finset V → P} (hw : K.IsFaceMonotone w) (k : ℕ)
    {a' a b : P} (ha'a : a' ≤ a) (hab : a ≤ b) :
    K.persistentSimplicialBetti hw k (ha'a.trans hab) ≤
      K.persistentSimplicialBetti hw k hab := by
  have : FiniteDimensional (ZMod 2) ((K.persistentHomologyDiagram hw k).obj b) := by
    rw [persistentHomologyDiagram_obj]
    exact finiteDimensional_zmodTwoHomology_of_finite (finite_faces_weightSublevel hK hw b) k
  exact CategoryTheory.persistentBetti_mono_left (K.persistentHomologyDiagram hw k) ha'a hab

/-- Unconditional death-parameter monotonicity of `persistentSimplicialBetti` when `K.faces` is
finite. -/
theorem persistentSimplicialBetti_mono_right {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) {w : Finset V → P} (hw : K.IsFaceMonotone w) (k : ℕ)
    {a b b' : P} (hab : a ≤ b) (hbb' : b ≤ b') :
    K.persistentSimplicialBetti hw k (hab.trans hbb') ≤
      K.persistentSimplicialBetti hw k hab := by
  have : FiniteDimensional (ZMod 2) ((K.persistentHomologyDiagram hw k).obj b) := by
    rw [persistentHomologyDiagram_obj]
    exact finiteDimensional_zmodTwoHomology_of_finite (finite_faces_weightSublevel hK hw b) k
  exact CategoryTheory.persistentBetti_mono_right (K.persistentHomologyDiagram hw k) hab hbb'

/-- Unconditional nested-interval monotonicity of `persistentSimplicialBetti` when `K.faces` is
finite. -/
theorem persistentSimplicialBetti_mono {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) {w : Finset V → P} (hw : K.IsFaceMonotone w) (k : ℕ)
    {a' a b b' : P} (ha'a : a' ≤ a) (hab : a ≤ b) (hbb' : b ≤ b') :
    K.persistentSimplicialBetti hw k (ha'a.trans (hab.trans hbb')) ≤
      K.persistentSimplicialBetti hw k hab := by
  have : FiniteDimensional (ZMod 2) ((K.persistentHomologyDiagram hw k).obj b) := by
    rw [persistentHomologyDiagram_obj]
    exact finiteDimensional_zmodTwoHomology_of_finite (finite_faces_weightSublevel hK hw b) k
  exact CategoryTheory.persistentBetti_mono (K.persistentHomologyDiagram hw k) ha'a hab hbb'

/-- On the single-vertex threshold filtration at `(v, w₀)`, whenever `w₀ ≤ a` and `a ≤ b`, the
degree-`0` persistent Betti number equals `1`. -/
theorem persistentSimplicialBetti_vertexThreshold_zero_of_le (v : V) {w₀ a b : P}
    (ha : w₀ ≤ a) (hab : a ≤ b) :
    (ofVertex v).persistentSimplicialBetti (isFaceMonotone_const (ofVertex v) w₀) 0 hab = 1 := by
  let hw := isFaceMonotone_const (ofVertex v) w₀
  let D := (ofVertex v).persistentHomologyDiagram hw 0
  rw [persistentSimplicialBetti_def, CategoryTheory.persistentBetti_def]
  have hsub_le : (ofVertex v).weightSublevel hw b ≤ (ofVertex v).weightSublevel hw a := by
    rw [weightSublevel_ofVertex_const_of_le v (ha.trans hab),
      weightSublevel_ofVertex_const_of_le v ha]
  have htop : CategoryTheory.persistentSubmodule D hab = ⊤ := by
    rw [eq_top_iff]
    intro y _
    rw [CategoryTheory.mem_persistentSubmodule_iff]
    let g : D.obj b ⟶ D.obj a := (zmodTwoHomologyFunctor V 0).map (homOfLE hsub_le)
    refine ⟨g.hom y, ?_⟩
    have hmor :
        homOfLE hsub_le ≫ homOfLE ((ofVertex v).weightSublevel_mono hw hab) =
          𝟙 ((ofVertex v).weightSublevel hw b) := Subsingleton.elim _ _
    have hcomp : g ≫ D.map (homOfLE hab) = 𝟙 (D.obj b) := by
      change (zmodTwoHomologyFunctor V 0).map (homOfLE hsub_le) ≫
        (zmodTwoHomologyFunctor V 0).map (homOfLE ((ofVertex v).weightSublevel_mono hw hab)) =
        𝟙 ((zmodTwoHomologyFunctor V 0).obj ((ofVertex v).weightSublevel hw b))
      rw [← (zmodTwoHomologyFunctor V 0).map_comp, hmor, (zmodTwoHomologyFunctor V 0).map_id]
    simpa only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
      LinearMap.id_apply] using congrArg (fun f : D.obj b ⟶ D.obj b ↦ f.hom y) hcomp
  rw [htop, finrank_top]
  change Module.finrank (ZMod 2) (((ofVertex v).persistentHomologyDiagram hw 0).obj b) = 1
  rw [← vertexThresholdDiagram_def]
  exact finrank_vertexThresholdDiagram_zero_of_le v (ha.trans hab)

/-- Above the birth threshold (`w₀ ≤ a ≤ b`), the degree-`0` persistent Betti number of `ofVertex v`
under constant weight `w₀` is strictly positive. -/
theorem persistentSimplicialBetti_vertexThreshold_zero_pos_of_le (v : V) {w₀ a b : P}
    (ha : w₀ ≤ a) (hab : a ≤ b) :
    0 < (ofVertex v).persistentSimplicialBetti (isFaceMonotone_const (ofVertex v) w₀) 0 hab := by
  rw [persistentSimplicialBetti_vertexThreshold_zero_of_le v ha hab]
  exact Nat.zero_lt_one

/-- When `¬ w₀ ≤ a` and `a ≤ b`, the persistent Betti number of `ofVertex v` under constant weight
`w₀` vanishes in every degree `k : ℕ`. -/
theorem persistentSimplicialBetti_vertexThreshold_of_not_le (v : V) {w₀ a b : P}
    (ha : ¬ w₀ ≤ a) (hab : a ≤ b) (k : ℕ) :
    (ofVertex v).persistentSimplicialBetti (isFaceMonotone_const (ofVertex v) w₀) k hab = 0 := by
  rw [persistentSimplicialBetti_def, CategoryTheory.persistentBetti_def]
  have hbot :
      CategoryTheory.persistentSubmodule
        ((ofVertex v).persistentHomologyDiagram (isFaceMonotone_const (ofVertex v) w₀) k) hab =
        ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨x, rfl⟩
    have : Subsingleton
        (((ofVertex v).persistentHomologyDiagram
          (isFaceMonotone_const (ofVertex v) w₀) k).obj a) := by
      rw [← vertexThresholdDiagram_def]
      exact subsingleton_vertexThresholdDiagram_of_not_le v ha k
    rw [Subsingleton.elim x 0, map_zero, Submodule.mem_bot]
  rw [hbot, finrank_bot]

end SimplicialPersistentBetti

end PreAbstractSimplicialComplex

end
