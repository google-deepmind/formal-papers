module

public import PaperLib.Combinatorics.Digraph.Dichromatic
public import PaperLib.Combinatorics.Digraph.Metric

/-!
# Dichromatic Theory Extensions: Union Bounds, SCC Formulas, and Distance Layers

Extension and compatibility lemmas building on `PaperLib.Combinatorics.Digraph.Dichromatic` and
`PaperLib.Combinatorics.Digraph.Domination`:
1. Subset monotonicity, union/complement/difference, and single-vertex insertion bounds.
2. `SimpleGraph.toDigraph` correspondence aliases (`SimpleGraph.toDigraph_*`).
3. Strongly connected component (SCC) maximum formula and attainment.
4. BFS out- and in-distance-layer halving bounds for strongly connected digraphs.
5. Non-vacuity and looplessness-sharpness checks on `Fin 3` and `Fin 2`.

## References

* Raphael Steiner, *Subdivisions with congruence constraints in digraphs of large chromatic
  number*, arXiv:2208.06358 (2022) (source licensed under CC BY 4.0).
-/

public section

open Function Relation

namespace Digraph

/-! ### 1. Monotonicity, Union, Difference, and Single-Vertex Insertion Bounds -/

section UnionAndInsertion
variable {V : Type*}

/-- Subset monotonicity of `n`-acyclic colorability for induced subdigraphs. -/
theorem AcyclicColorable.induce_mono_subset {D : Digraph V} {S T : Set V} {k : ℕ}
    (hT : (D.induce T).AcyclicColorable k) (hST : S ⊆ T) :
    (D.induce S).AcyclicColorable k := by
  obtain ⟨c, hc⟩ := acyclicColorable_iff.mp hT
  refine acyclicColorable_iff.mpr ⟨fun x ↦ c ⟨x.val, hST x.property⟩, fun a ↦ ?_⟩
  let φ : ((D.induce S).induce ((fun x : S ↦ c ⟨x.val, hST x.property⟩) ⁻¹' {a})).Hom
      ((D.induce T).induce (c ⁻¹' {a})) :=
    ⟨fun x ↦ ⟨⟨x.val.val, hST x.val.property⟩, x.property⟩, fun {u v} huv ↦ by simpa [induce_adj]
        using huv⟩
  exact φ.isAcyclic_of_codomain (hc a)

/-- Subset monotonicity of `Digraph.echromaticNumber` for induced subdigraphs. -/
theorem echromaticNumber_induce_mono_subset {D : Digraph V} {S T : Set V} (hST : S ⊆ T) :
    (D.induce S).echromaticNumber ≤ (D.induce T).echromaticNumber :=
  echromaticNumber_induce_mono D hST

/-- Subset monotonicity of `Digraph.chromaticNumber` for finite loopless induced subdigraphs. -/
theorem chromaticNumber_induce_mono_subset [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    {S T : Set V} (hST : S ⊆ T) :
    (D.induce S).chromaticNumber ≤ (D.induce T).chromaticNumber :=
  chromaticNumber_induce_mono hD hST

/-- Disjoint-palette union of acyclic colorings on `D.induce S` and `D.induce T`. -/
theorem AcyclicColorable.union_induce {D : Digraph V} {S T : Set V} {m n : ℕ}
    (hS : (D.induce S).AcyclicColorable m) (hT : (D.induce T).AcyclicColorable n) :
    (D.induce (S ∪ T)).AcyclicColorable (m + n) :=
  hS.union hT

/-- Combining acyclic colorings on `S` and `Sᶜ` yields an acyclic `(m + n)`-coloring of `D`. -/
theorem AcyclicColorable.of_induce_compl {D : Digraph V} {S : Set V} {m n : ℕ}
    (hS : (D.induce S).AcyclicColorable m) (hSc : (D.induce Sᶜ).AcyclicColorable n) :
    D.AcyclicColorable (m + n) :=
  acyclicColorable_of_union (fun v ↦ Classical.em (v ∈ S)) hS hSc

/-- Subadditivity of `Digraph.echromaticNumber` under vertex unions. -/
theorem echromaticNumber_induce_union_le_add (D : Digraph V) (S T : Set V) :
    (D.induce (S ∪ T)).echromaticNumber ≤
      (D.induce S).echromaticNumber + (D.induce T).echromaticNumber :=
  echromaticNumber_induce_union_le D S T

/-- Subadditivity of `Digraph.chromaticNumber` under vertex unions on finite loopless digraphs. -/
theorem chromaticNumber_induce_union_le_add [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    (S T : Set V) :
    (D.induce (S ∪ T)).chromaticNumber ≤
      (D.induce S).chromaticNumber + (D.induce T).chromaticNumber :=
  chromaticNumber_induce_union_le hD S T

/-- Partition bound for `Digraph.echromaticNumber` across `S` and `Sᶜ`. -/
theorem echromaticNumber_le_add_echromaticNumber_induce (D : Digraph V) (S : Set V) :
    D.echromaticNumber ≤ (D.induce S).echromaticNumber + (D.induce Sᶜ).echromaticNumber := by
  let φ : (D.induce Set.univ).Iso D := ⟨Equiv.Set.univ V, by intro _ _; simp [induce_adj]⟩
  have hle := echromaticNumber_induce_union_le D S Sᶜ
  rwa [Set.union_compl_self, φ.echromaticNumber_eq] at hle

/-- Partition bound for `Digraph.chromaticNumber` across `S` and `Sᶜ` (finite loopless). -/
theorem chromaticNumber_le_add_chromaticNumber_induce [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) (S : Set V) :
    D.chromaticNumber ≤ (D.induce S).chromaticNumber + (D.induce Sᶜ).chromaticNumber := by
  let φ : (D.induce Set.univ).Iso D := ⟨Equiv.Set.univ V, by intro _ _; simp [induce_adj]⟩
  have hle := chromaticNumber_induce_union_le hD S Sᶜ
  rwa [Set.union_compl_self, φ.chromaticNumber_eq] at hle

/-- Partition bound splitting `S` into `Z` and `S \ Z` for `echromaticNumber`. -/
theorem echromaticNumber_induce_le_add_sdiff (D : Digraph V) {Z S : Set V} (hZS : Z ⊆ S) :
    (D.induce S).echromaticNumber ≤
      (D.induce Z).echromaticNumber + (D.induce (S \ Z)).echromaticNumber := by
  have h := echromaticNumber_induce_union_le D Z (S \ Z)
  rwa [Set.union_sdiff_cancel hZS] at h

/-- Partition bound splitting `S` into `Z` and `S \ Z` for `chromaticNumber` (finite loopless). -/
theorem chromaticNumber_induce_le_add_sdiff [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    {Z S : Set V} (hZS : Z ⊆ S) :
    (D.induce S).chromaticNumber ≤
      (D.induce Z).chromaticNumber + (D.induce (S \ Z)).chromaticNumber := by
  have h := chromaticNumber_induce_union_le hD Z (S \ Z)
  rwa [Set.union_sdiff_cancel hZS] at h

/-- Single-vertex insertion increases `echromaticNumber` by at most `1` when `D` is loopless. -/
theorem IsLoopless.echromaticNumber_induce_insert_le {D : Digraph V} (hD : D.IsLoopless)
    (v : V) (S : Set V) :
    (D.induce (insert v S)).echromaticNumber ≤ (D.induce S).echromaticNumber + 1 := by
  have hacyc : (D.induce ({v} : Set V)).IsAcyclic := by
    rw [isAcyclic_iff]; intro x hxx
    obtain ⟨y, hxy, -⟩ := TransGen.head'_iff.mp hxx
    have hadj : D.Adj x.val y.val := induce_adj.mp hxy
    rw [Set.mem_singleton_iff.mp x.property, Set.mem_singleton_iff.mp y.property] at hadj
    exact hD.not_adj_self v hadj
  have hsing : (D.induce ({v} : Set V)).echromaticNumber ≤ 1 :=
    (acyclicColorable_one_iff.mpr hacyc).echromaticNumber_le
  have hle := echromaticNumber_induce_union_le D {v} S
  rw [Set.singleton_union] at hle
  exact hle.trans ((add_le_add hsing le_rfl).trans_eq (add_comm _ _))

/-- Single-vertex insertion increases `chromaticNumber` by at most `1` (finite loopless). -/
theorem IsLoopless.chromaticNumber_induce_insert_le [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) (v : V) (S : Set V) :
    (D.induce (insert v S)).chromaticNumber ≤ (D.induce S).chromaticNumber + 1 := by
  have hle := hD.echromaticNumber_induce_insert_le v S
  rwa [← natCast_chromaticNumber_eq_echromaticNumber (hD.induce (insert v S)),
    ← natCast_chromaticNumber_eq_echromaticNumber (hD.induce S),
    ← Nat.cast_add_one, Nat.cast_le] at hle

end UnionAndInsertion
end Digraph

/-! ### 2. SimpleGraph.toDigraph Dichromatic Correspondence -/

namespace SimpleGraph
section DichromaticCorrespondence
variable {V : Type*}

/-- A map `c : V → α` is an acyclic coloring of `G.toDigraph` iff it is a proper coloring of `G`. -/
theorem toDigraph_isAcyclicColoring_iff {G : SimpleGraph V} {α : Type*} {c : V → α} :
    G.toDigraph.IsAcyclicColoring c ↔ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v :=
  G.isAcyclicColoring_toDigraph_iff c

/-- `G.toDigraph` is `k`-acyclically colorable iff `G` is properly `k`-colorable. -/
theorem toDigraph_acyclicColorable_iff {G : SimpleGraph V} {k : ℕ} :
    G.toDigraph.AcyclicColorable k ↔ G.Colorable k :=
  G.acyclicColorable_toDigraph_iff k

/-- Extended dichromatic number of `G.toDigraph` equals `G.chromaticNumber`. -/
theorem toDigraph_echromaticNumber (G : SimpleGraph V) :
    G.toDigraph.echromaticNumber = G.chromaticNumber :=
  G.echromaticNumber_toDigraph

/-- Natural-number dichromatic number of `G.toDigraph` equals `G.chromaticNumber.toNat`. -/
theorem toDigraph_chromaticNumber (G : SimpleGraph V) :
    G.toDigraph.chromaticNumber = G.chromaticNumber.toNat :=
  G.chromaticNumber_toDigraph

/-- `G.toDigraph` is acyclic if and only if `G = ⊥`. -/
theorem toDigraph_isAcyclic_iff {G : SimpleGraph V} : G.toDigraph.IsAcyclic ↔ G = ⊥ := by
  rw [← Digraph.acyclicColorable_one_iff, G.acyclicColorable_toDigraph_iff,
    SimpleGraph.colorable_one_iff]

end DichromaticCorrespondence
end SimpleGraph

namespace Digraph

/-! ### 3. Strongly Connected Component Maximum Formula -/

section SCCMaximum
variable {V : Type*}

/-- A digraph is `k`-acyclically colorable iff every SCC induces a `k`-acyclically colorable
subdigraph. -/
theorem acyclicColorable_iff_scc_induce {D : Digraph V} {k : ℕ} :
    D.AcyclicColorable k ↔ ∀ C : D.SCC, (D.induce C.carrier).AcyclicColorable k :=
  acyclicColorable_iff_forall_scc

/-- Extended dichromatic number equals `⨆ C : D.SCC, (D.induce C.carrier).echromaticNumber`. -/
theorem echromaticNumber_eq_iSup_scc_induce (D : Digraph V) :
    D.echromaticNumber = ⨆ C : D.SCC, (D.induce C.carrier).echromaticNumber :=
  echromaticNumber_eq_iSup_scc D

/-- Finite loopless `chromaticNumber` equals the supremum over all SCCs `C : D.SCC`. -/
theorem chromaticNumber_eq_iSup_scc_induce [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    D.chromaticNumber = ⨆ C : D.SCC, (D.induce C.carrier).chromaticNumber := by
  have : Finite D.SCC := Finite.of_surjective D.toSCC D.toSCC_surjective
  by_cases hV : Nonempty V
  · have : Nonempty D.SCC := ⟨D.toSCC (Classical.arbitrary V)⟩
    refine le_antisymm ?_ (ciSup_le fun C ↦ chromaticNumber_induce_le hD C.carrier)
    refine (chromaticNumber_le_iff_acyclicColorable hD).mpr (acyclicColorable_iff_forall_scc.mpr
      fun C ↦ (chromaticNumber_le_iff_acyclicColorable (hD.induce C.carrier)).mp ?_)
    exact le_ciSup (Set.finite_range fun C' : D.SCC ↦
      (D.induce C'.carrier).chromaticNumber).bddAbove C
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty D.SCC := ⟨fun C ↦ IsEmpty.false (D.toSCC_surjective C).choose⟩
    rw [chromaticNumber_of_isEmpty, iSup_of_empty]; rfl

/-- Every finite nonempty loopless digraph has an SCC attaining its chromatic number. -/
theorem exists_scc_induce_chromaticNumber_eq [Finite V] [Nonempty V] {D : Digraph V}
    (hD : D.IsLoopless) :
    ∃ C : D.SCC, (D.induce C.carrier).chromaticNumber = D.chromaticNumber :=
  exists_scc_chromaticNumber_eq hD

end SCCMaximum

/-! ### 4. BFS Distance-Layer Halving Bounds -/

section DistanceLayerHalving
variable {V : Type*}

/-- If every out-distance layer `D.distLayer v i` of a strongly connected digraph `D` is
`k`-acyclically colorable, then `D` is `(2 * k)`-acyclically colorable. -/
theorem IsStronglyConnected.acyclicColorable_two_mul_of_distLayer {D : Digraph V}
    (hD : D.IsStronglyConnected) (v : V) {k : ℕ}
    (hc : ∀ i : ℕ, (D.induce (D.distLayer v i)).AcyclicColorable k) :
    D.AcyclicColorable (2 * k) := by
  classical
  choose f hf using fun i : ℕ ↦ acyclicColorable_iff.mp (hc i)
  let cPair : V → Fin 2 × Fin k := fun w ↦
    (⟨D.dist v w % 2, Nat.mod_lt _ (by decide)⟩,
      f (D.dist v w) ⟨w, (hD.mem_distLayer_iff_dist).mpr rfl⟩)
  let c : V → Fin (2 * k) := finProdFinEquiv ∘ cPair
  refine acyclicColorable_iff.mpr ⟨c, fun a ↦ isAcyclic_iff.mpr fun x hxx ↦ ?_⟩
  let E := D.induce (c ⁻¹' {a})
  have hdist_adj : ∀ {y z : ↥(c ⁻¹' {a})}, E.Adj y z → D.dist v z.val ≤ D.dist v y.val := by
    intro y z hyz; have htri := hD.dist_triangle v y.val z.val
    have hstep := hD.dist_le_of_adj (induce_adj.mp hyz)
    have hmod : D.dist v y.val % 2 = D.dist v z.val % 2 :=
      congrArg (fun p ↦ p.1.val) (finProdFinEquiv.injective (y.property.trans z.property.symm))
    omega
  have hdist_mono : ∀ {y z : ↥(c ⁻¹' {a})},
      ReflTransGen E.Adj y z → D.dist v z.val ≤ D.dist v y.val := fun hyz ↦ by
    induction hyz with | refl => exact le_rfl | tail _ h ih => exact (hdist_adj h).trans ih
  let i := D.dist v x.val; let b : Fin k := (cPair x.val).2
  have hmem_col : ∀ (y : ↥(c ⁻¹' {a})) (hxy : ReflTransGen E.Adj x y)
      (hyx : ReflTransGen E.Adj y x),
      ∃ hS : y.val ∈ D.distLayer v i, f i ⟨y.val, hS⟩ = b := fun y hxy hyx ↦ by
    have hy_mem : y.val ∈ D.distLayer v i :=
      (hD.mem_distLayer_iff_dist).mpr (le_antisymm (hdist_mono hxy) (hdist_mono hyx))
    have hagree : ∀ (j : ℕ) (w : V) (hw : w ∈ D.distLayer v j),
        D.dist v w = j → f j ⟨w, hw⟩ = (cPair w).2 := fun j w hw hj ↦ by cases hj; rfl
    refine ⟨hy_mem, ?_⟩
    rw [hagree i y.val hy_mem ((hD.mem_distLayer_iff_dist).mp hy_mem)]
    exact congrArg Prod.snd (finProdFinEquiv.injective (y.property.trans x.property.symm))
  obtain ⟨hxS, hxT⟩ := hmem_col x .refl .refl
  have hlift : ∀ {w : ↥(c ⁻¹' {a})}, TransGen E.Adj x w → ReflTransGen E.Adj w x →
      ∀ (hwS : w.val ∈ D.distLayer v i) (hwT : f i ⟨w.val, hwS⟩ = b),
        TransGen ((D.induce (D.distLayer v i)).induce (f i ⁻¹' {b})).Adj
          ⟨⟨x.val, hxS⟩, hxT⟩ ⟨⟨w.val, hwS⟩, hwT⟩ := by
    intro w hxw hwx hwS hwT
    induction hxw with
    | single hadj => exact .single (by simpa [E, induce_adj] using hadj)
    | tail hxy hyw ih =>
      obtain ⟨hyS, hyT⟩ := hmem_col _ hxy.to_reflTransGen (ReflTransGen.head hyw hwx)
      exact (ih (ReflTransGen.head hyw hwx) hyS hyT).tail (by simpa [E, induce_adj] using hyw)
  exact (isAcyclic_iff.mp (hf i b)) ⟨⟨x.val, hxS⟩, hxT⟩ (hlift hxx .refl hxS hxT)

/-- `D.echromaticNumber` is at most twice the supremum over out-distance layers. -/
theorem IsStronglyConnected.echromaticNumber_le_two_mul_iSup_distLayer {D : Digraph V}
    (hD : D.IsStronglyConnected) (v : V) :
    D.echromaticNumber ≤ 2 * ⨆ i : ℕ, (D.induce (D.distLayer v i)).echromaticNumber := by
  set s := ⨆ i : ℕ, (D.induce (D.distLayer v i)).echromaticNumber
  by_cases hs : s = ⊤; · simp [hs]
  have hs_le : ∀ i : ℕ, (D.induce (D.distLayer v i)).AcyclicColorable s.toNat := fun i ↦ by
    rw [← echromaticNumber_le_iff_acyclicColorable, ENat.natCast_toNat hs]
    exact le_iSup (fun j : ℕ ↦ (D.induce (D.distLayer v j)).echromaticNumber) i
  have hcol := (hD.acyclicColorable_two_mul_of_distLayer v hs_le).echromaticNumber_le
  rwa [Nat.cast_mul, Nat.cast_ofNat, ENat.natCast_toNat hs] at hcol

/-- `D.echromaticNumber` is at most twice the supremum over in-distance layers. -/
theorem IsStronglyConnected.echromaticNumber_le_two_mul_iSup_inDistLayer {D : Digraph V}
    (hD : D.IsStronglyConnected) (v : V) :
    D.echromaticNumber ≤
      2 * ⨆ i : ℕ, (D.induce (D.reverse.distLayer v i)).echromaticNumber := by
  have hrev :=
    (isStronglyConnected_reverse_iff.mpr hD).echromaticNumber_le_two_mul_iSup_distLayer v
  simpa [echromaticNumber_reverse, ← reverse_induce] using hrev

/-- In a finite strongly connected loopless digraph, some out-distance layer satisfies
`D.chromaticNumber ≤ 2 * (D.induce (D.distLayer v i)).chromaticNumber`. -/
theorem IsStronglyConnected.exists_distLayer_two_mul_chromaticNumber_ge [Finite V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (hloop : D.IsLoopless) (v : V) :
    ∃ i : ℕ, D.chromaticNumber ≤ 2 * (D.induce (D.distLayer v i)).chromaticNumber := by
  let s : Finset ℕ := Finset.range (D.ecc v + 1)
  obtain ⟨i₀, _, hi₀⟩ := s.exists_mem_eq_sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    fun i ↦ (D.induce (D.distLayer v i)).chromaticNumber
  have hle_all : ∀ i : ℕ, (D.induce (D.distLayer v i)).echromaticNumber ≤
      ((D.induce (D.distLayer v i₀)).chromaticNumber : ℕ∞) := fun i ↦ by
    rw [← natCast_chromaticNumber_eq_echromaticNumber (hloop.induce _), Nat.cast_le]
    by_cases hi : i ≤ D.ecc v
    · rw [← hi₀]; exact Finset.le_sup' (fun j ↦ (D.induce (D.distLayer v j)).chromaticNumber)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    · have : IsEmpty ↥(D.distLayer v i) := Set.isEmpty_coe_sort.mpr
        (Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ hi (hD.mem_distLayer_le_ecc hw))
      simp [chromaticNumber_of_isEmpty]
  have hmul := (hD.echromaticNumber_le_two_mul_iSup_distLayer v).trans
    (mul_le_mul_right (iSup_le hle_all) 2)
  rw [← natCast_chromaticNumber_eq_echromaticNumber hloop, ← Nat.cast_ofNat (n := 2),
    ← Nat.cast_mul, Nat.cast_le] at hmul
  exact ⟨i₀, hmul⟩

/-- In a finite strongly connected loopless digraph, some in-distance layer satisfies
`D.chromaticNumber ≤ 2 * (D.induce (D.reverse.distLayer v i)).chromaticNumber`. -/
theorem IsStronglyConnected.exists_inDistLayer_two_mul_chromaticNumber_ge [Finite V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (hloop : D.IsLoopless) (v : V) :
    ∃ i : ℕ, D.chromaticNumber ≤ 2 * (D.induce (D.reverse.distLayer v i)).chromaticNumber := by
  obtain ⟨i, hi⟩ :=
    (isStronglyConnected_reverse_iff.mpr hD).exists_distLayer_two_mul_chromaticNumber_ge
      (isLoopless_reverse_iff.mpr hloop) v
  exact ⟨i, by simpa [chromaticNumber_reverse, ← reverse_induce] using hi⟩

end DistanceLayerHalving

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuous `Fin 3` witness on `cycleFinThree`: loopless, strongly connected, dichromatic
number `2`, layer chromatic numbers `≤ 1` (attaining `2 = 2 * 1`), and a `3`-cycle. -/
example :
    cycleFinThree.IsLoopless ∧ cycleFinThree.IsStronglyConnected ∧
      cycleFinThree.echromaticNumber = 2 ∧ cycleFinThree.chromaticNumber = 2 ∧
      (∀ i : ℕ, (cycleFinThree.induce (cycleFinThree.distLayer 0 i)).chromaticNumber ≤ 1) ∧
      cycleFinThree.IsDirectedCycle ([0, 1, 2] : List (Fin 3)) ∧
      2 ≤ ([0, 1, 2] : List (Fin 3)).length := by
  have hloop : cycleFinThree.IsLoopless := fun v hv ↦ by fin_cases v <;> simp at hv
  have hsc := isStronglyConnected_cycleFinThree
  have hnot1 : ¬ cycleFinThree.AcyclicColorable 1 := by
    rw [acyclicColorable_one_iff, isAcyclic_iff]
    have h01 : cycleFinThree.Adj 0 1 := by simp
    have h12 : cycleFinThree.Adj 1 2 := by simp
    have h20 : cycleFinThree.Adj 2 0 := by simp
    exact fun h ↦ h 0 (((TransGen.single h01).tail h12).tail h20)
  have hcol2 : cycleFinThree.AcyclicColorable 2 := by
    let c : Fin 3 → Fin 2 := fun i ↦ if i.val < 2 then 0 else 1
    refine acyclicColorable_iff.mpr ⟨c, fun a ↦ isAcyclic_iff.mpr fun x hxx ↦ ?_⟩
    have hlt : ∀ {u v : ↥(c ⁻¹' {a})},
        (cycleFinThree.induce (c ⁻¹' {a})).Adj u v → u.val.val < v.val.val := by
      rintro ⟨u, hu⟩ ⟨v, hv⟩ huv; have hadj : cycleFinThree.Adj u v := induce_adj.mp huv
      have hu' : c u = a := hu; have hv' : c v = a := hv
      fin_cases a <;> fin_cases u <;> fin_cases v <;> simp_all [c]
    have htg : ∀ {u v : ↥(c ⁻¹' {a})},
        TransGen (cycleFinThree.induce (c ⁻¹' {a})).Adj u v → u.val.val < v.val.val := fun huv ↦ by
      induction huv with | single h => exact hlt h | tail _ h ih => exact ih.trans (hlt h)
    exact Nat.lt_irrefl x.val.val (htg hxx)
  have hechi : cycleFinThree.echromaticNumber = 2 :=
    (echromaticNumber_eq_add_one_iff (n := 1)).mpr ⟨hcol2, hnot1⟩
  have hlayer : ∀ i : ℕ,
      (cycleFinThree.induce (cycleFinThree.distLayer 0 i)).chromaticNumber ≤ 1 := fun i ↦ by
    rw [chromaticNumber_le_iff_acyclicColorable (hloop.induce _), acyclicColorable_one_iff,
      isAcyclic_iff]
    intro x hxx; obtain ⟨y, hxy, -⟩ := TransGen.head'_iff.mp hxx
    have hadj : cycleFinThree.Adj x.val y.val := induce_adj.mp hxy
    have hd2 : cycleFinThree.dist 0 2 = 2 := by
      have h02 : cycleFinThree.dist 0 2 ≤ 2 := (hsc.dist_triangle 0 1 2).trans
        (add_le_add (hsc.dist_le_of_adj (by simp)) (hsc.dist_le_of_adj (by simp)))
      have hpos : 0 < cycleFinThree.dist 0 2 := hsc.dist_pos_of_ne (by decide)
      have hne1 : cycleFinThree.dist 0 2 ≠ 1 :=
        mt hsc.dist_eq_one_iff.mp (by simp)
      omega
    have hd : ∀ w : Fin 3, cycleFinThree.dist 0 w = w.val := fun w ↦ by
      fin_cases w; · exact dist_self cycleFinThree 0
      · exact hsc.dist_eq_one_of_adj_of_ne (by simp) (by decide)
      · exact hd2
    exact hloop x.val ((Fin.ext ((hd x.val).symm.trans
        (((hsc.mem_distLayer_iff_dist).mp x.property).trans
      (((hsc.mem_distLayer_iff_dist).mp y.property).symm.trans (hd y.val))))) ▸ hadj)
  exact ⟨hloop, hsc, hechi, by rw [chromaticNumber_def, hechi]; rfl, hlayer,
    ⟨by simp, by decide, by simp [List.isChain_cons_cons], by simp⟩, by simp⟩

/-- Non-vacuous `SimpleGraph.toDigraph` witness on `⊤ : SimpleGraph (Fin 3)`. -/
example :
    ((⊤ : SimpleGraph (Fin 3)).toDigraph).chromaticNumber = 3 ∧
      ((⊤ : SimpleGraph (Fin 3)).toDigraph).IsLoopless ∧
      ∃ C : List (Fin 3),
        ((⊤ : SimpleGraph (Fin 3)).toDigraph).IsDirectedCycle C ∧ 3 ≤ C.length := by
  have hchi : ((⊤ : SimpleGraph (Fin 3)).toDigraph).chromaticNumber = 3 := by
    rw [SimpleGraph.toDigraph_chromaticNumber, SimpleGraph.chromaticNumber_top]; simp
  have hloop := SimpleGraph.isLoopless_toDigraph (⊤ : SimpleGraph (Fin 3))
  exact ⟨hchi, hloop, hloop.exists_isDirectedCycle_length_ge_of_le_chromaticNumber (k := 3)
    (by decide) hchi.ge⟩

/-- Non-strongly-connected witness on `twoCycleWithTailFinThree`. -/
example :
    ¬ twoCycleWithTailFinThree.IsStronglyConnected ∧ twoCycleWithTailFinThree.IsLoopless ∧
      twoCycleWithTailFinThree.chromaticNumber = 2 ∧
      (twoCycleWithTailFinThree.induce
        (twoCycleWithTailFinThree.toSCC 0).carrier).chromaticNumber = 2 := by
  have hloop : twoCycleWithTailFinThree.IsLoopless := fun v hv ↦ by fin_cases v <;> simp at hv
  have hnot_sc : ¬ twoCycleWithTailFinThree.IsStronglyConnected := fun hsc ↦ by
    have hinv : ∀ {u v : Fin 3}, ReflTransGen twoCycleWithTailFinThree.Adj u v →
        u = 0 ∨ u = 1 → v = 0 ∨ v = 1 := fun huv hu ↦ by
      induction huv with
      | refl => exact hu | tail _ hxy ih => rcases ih with rfl | rfl <;> simp_all
    rcases hinv (hsc 0 2) (.inl rfl) with h | h <;> exact absurd h (by decide)
  have hnot1 : ¬ twoCycleWithTailFinThree.AcyclicColorable 1 := by
    rw [acyclicColorable_one_iff, isAcyclic_iff]
    have h01 : twoCycleWithTailFinThree.Adj 0 1 := by simp
    have h10 : twoCycleWithTailFinThree.Adj 1 0 := by simp
    exact fun h ↦ h 0 ((TransGen.single h01).tail h10)
  have hcol2 : twoCycleWithTailFinThree.AcyclicColorable 2 := by
    let c : Fin 3 → Fin 2 := fun i ↦ if i = 0 then 0 else 1
    refine acyclicColorable_iff.mpr ⟨c, fun a ↦ isAcyclic_iff.mpr ?_⟩
    rintro ⟨x, hx⟩ hxx; obtain ⟨⟨y, hy⟩, hxy, -⟩ := TransGen.head'_iff.mp hxx
    have hadj : twoCycleWithTailFinThree.Adj x y := induce_adj.mp hxy
    have hx' : c x = a := hx; have hy' : c y = a := hy
    fin_cases a <;> fin_cases x <;> fin_cases y <;> simp_all [c]
  have hchi : twoCycleWithTailFinThree.chromaticNumber = 2 := by
    rw [chromaticNumber_def, (echromaticNumber_eq_add_one_iff (n := 1)).mpr ⟨hcol2, hnot1⟩]; rfl
  have h01_scc : (1 : Fin 3) ∈ (twoCycleWithTailFinThree.toSCC 0).carrier := by
    rw [SCC.mem_carrier, toSCC_eq_iff]; exact ⟨.single (by simp), .single (by simp)⟩
  have hscc_ge : 2 ≤ (twoCycleWithTailFinThree.induce
      (twoCycleWithTailFinThree.toSCC 0).carrier).chromaticNumber := by
    by_contra hlt; push Not at hlt
    have h1 := (chromaticNumber_le_iff_acyclicColorable (n := 1)
      (hloop.induce (twoCycleWithTailFinThree.toSCC 0).carrier)).mp (by omega)
    rw [acyclicColorable_one_iff, isAcyclic_iff] at h1
    exact h1 ⟨0, SCC.mem_carrier_self _ 0⟩
      ((TransGen.single (induce_adj.mpr (by simp) : (twoCycleWithTailFinThree.induce
        (twoCycleWithTailFinThree.toSCC 0).carrier).Adj ⟨0, SCC.mem_carrier_self _ 0⟩
        ⟨1, h01_scc⟩)).tail (induce_adj.mpr (by simp)))
  exact ⟨hnot_sc, hloop, hchi, le_antisymm ((chromaticNumber_induce_le hloop
    (twoCycleWithTailFinThree.toSCC 0).carrier).trans hchi.le) hscc_ge⟩

/-- Sharpness witness for looplessness: `diagDigraph (Fin 2)` fails `IsLoopless` and has
`echromaticNumber = ⊤` (`chromaticNumber = 0`), yet no directed cycle of length `≥ 2`. -/
theorem diagDigraph_fin_two_loopless_sharpness :
    ¬ (diagDigraph (Fin 2)).IsLoopless ∧
      (2 : ℕ∞) ≤ (diagDigraph (Fin 2)).echromaticNumber ∧
      (diagDigraph (Fin 2)).chromaticNumber = 0 ∧
      ¬ ∃ C : List (Fin 2), (diagDigraph (Fin 2)).IsDirectedCycle C ∧ 2 ≤ C.length := by
  have hnloop : ¬ (diagDigraph (Fin 2)).IsLoopless := fun h ↦ h 0 rfl
  have hechi_top : (diagDigraph (Fin 2)).echromaticNumber = ⊤ := by
    by_contra hne; obtain ⟨n, hn⟩ := echromaticNumber_ne_top_iff.mp hne; exact hnloop hn.isLoopless
  have hnocyc : ¬ ∃ C : List (Fin 2), (diagDigraph (Fin 2)).IsDirectedCycle C ∧ 2 ≤ C.length := by
    rintro ⟨C, hC, hlen⟩
    have h0 : C[0]'(by omega) = C[1]'(by omega) :=
      List.isChain_iff_getElem.mp hC.isChain 0 (by omega)
    exact (by simp : (⟨0, by omega⟩ : Fin C.length) ≠ ⟨1, by omega⟩)
      (List.nodup_iff_injective_getElem.mp hC.nodup h0)
  exact ⟨hnloop, by rw [hechi_top]; exact le_top, by simp [chromaticNumber_def, hechi_top], hnocyc⟩

end Witnesses

end Digraph
