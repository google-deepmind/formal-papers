module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.SandersChain
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Algebra.FilterBasis
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Sequences

/-!
# Ultraproduct Groups and Locally Compact Lie-Model Quotients

Under standard Lean axioms, ultraproduct and locally compact model foundations for finite
approximate subgroups:

* `Group.UltraGroup`: ultraproduct of a sequence of groups `G : ℕ → Type 0` along the nonprincipal
  ultrafilter `Filter.hyperfilter ℕ`, together with internal subsets `Group.ultraSet`, algebraic
  closure (`∩`, `∪`, `⁻¹`, `*`, `^ k`, left translates, conjugation), countable saturation
  `Group.iInter_ultraSet_nonempty`, and uniform bounded-cardinality transfer.
* `Group.ApproxSeq`: a sequence of finite `K`-approximate subgroups `A n ⊆ G n` equipped with a
  uniform conjugation-invariant Sanders chain `S i n`.
* `Group.ApproxSeq.Model`: the locally compact Hausdorff first-countable topological group
  `boundedSubgroup ⧸ kernelSubgroup` whose neighborhood basis at `1` is the projected Sanders chain.
* Compactness of projected bounded internal subsets via sequential compactness and countable
  saturation, internal sandwiching between compact and open sets, and exact internal finite-subgroup
  pullbacks of compact open subgroups contained in `nbhd 1`.
-/

@[expose] public section

open Set Filter
open scoped Pointwise Topology Uniformity

namespace Group

/-! ### Ultraproduct Groups and Internal Subsets -/

section UltraGroup

/-- The fixed nonprincipal ultrafilter on `ℕ` used for ultraproduct limits. -/
noncomputable abbrev ultraFilter : Ultrafilter ℕ := Filter.hyperfilter ℕ

/-- The ultrafilter equivalence relation on dependent sequences `(n : ℕ) → G n`. -/
def ultraSetoid (G : ℕ → Type 0) : Setoid (∀ n : ℕ, G n) where
  r x y := ∀ᶠ n in (ultraFilter : Filter ℕ), x n = y n
  iseqv :=
    ⟨fun _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl,
     fun h ↦ h.mono fun _ hn ↦ hn.symm,
     fun h₁ h₂ ↦ (h₁.and h₂).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2⟩

/-- Ultraproduct of a sequence of types `G : ℕ → Type 0` along `ultraFilter`. -/
def UltraGroup (G : ℕ → Type 0) : Type 0 := Quotient (ultraSetoid G)

/-- Quotient projection from sequences `(n : ℕ) → G n` into `UltraGroup G`. -/
def UltraGroup.mk {G : ℕ → Type 0} (x : ∀ n : ℕ, G n) : UltraGroup G :=
  Quotient.mk (ultraSetoid G) x

/-- Definitional unfolding of `Group.UltraGroup.mk`. -/
theorem UltraGroup.mk_def {G : ℕ → Type 0} (x : ∀ n : ℕ, G n) :
    UltraGroup.mk x = Quotient.mk (ultraSetoid G) x := rfl

/-- Equality characterization in `Group.UltraGroup`. -/
@[simp] theorem UltraGroup.mk_eq_mk_iff {G : ℕ → Type 0} {x y : ∀ n : ℕ, G n} :
    UltraGroup.mk x = UltraGroup.mk y ↔ ∀ᶠ n in (ultraFilter : Filter ℕ), x n = y n :=
  Quotient.eq (r := ultraSetoid G)

/-- Surjectivity of `Group.UltraGroup.mk`. -/
theorem UltraGroup.mk_surjective {G : ℕ → Type 0} :
    Function.Surjective (UltraGroup.mk (G := G)) :=
  Quotient.mk_surjective

/-- Induction principle for `Group.UltraGroup`. -/
theorem UltraGroup.ind {G : ℕ → Type 0} {p : UltraGroup G → Prop}
    (h : ∀ x : ∀ n, G n, p (UltraGroup.mk x)) (g : UltraGroup G) : p g :=
  Quotient.ind h g

section GroupStructure

variable {G : ℕ → Type 0} [∀ n, Group (G n)]

/-- Pointwise group structure on `Group.UltraGroup G`. -/
instance instGroupUltraGroup : Group (UltraGroup G) where
  mul := Quotient.lift₂ (fun x y ↦ UltraGroup.mk fun n ↦ x n * y n) fun _ _ _ _ h1 h2 ↦
    UltraGroup.mk_eq_mk_iff.mpr <| (h1.and h2).mono fun _ ⟨a, b⟩ ↦ by rw [a, b]
  one := UltraGroup.mk fun _ ↦ 1
  inv := Quotient.lift (fun x ↦ UltraGroup.mk fun n ↦ (x n)⁻¹) fun _ _ h ↦
    UltraGroup.mk_eq_mk_iff.mpr <| h.mono fun _ hn ↦ by rw [hn]
  mul_assoc := fun a b c ↦ by
    obtain ⟨x, rfl⟩ := UltraGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := UltraGroup.mk_surjective b
    obtain ⟨z, rfl⟩ := UltraGroup.mk_surjective c
    exact UltraGroup.mk_eq_mk_iff.mpr <|
      Filter.Eventually.of_forall fun n ↦ mul_assoc (x n) (y n) (z n)
  one_mul := fun a ↦ by
    obtain ⟨x, rfl⟩ := UltraGroup.mk_surjective a
    exact UltraGroup.mk_eq_mk_iff.mpr (Filter.Eventually.of_forall fun n ↦ one_mul (x n))
  mul_one := fun a ↦ by
    obtain ⟨x, rfl⟩ := UltraGroup.mk_surjective a
    exact UltraGroup.mk_eq_mk_iff.mpr (Filter.Eventually.of_forall fun n ↦ mul_one (x n))
  inv_mul_cancel := fun a ↦ by
    obtain ⟨x, rfl⟩ := UltraGroup.mk_surjective a
    exact UltraGroup.mk_eq_mk_iff.mpr (Filter.Eventually.of_forall fun n ↦ inv_mul_cancel (x n))

@[simp] theorem UltraGroup.mk_one : UltraGroup.mk (fun n : ℕ ↦ (1 : G n)) = 1 := rfl

@[simp] theorem UltraGroup.mk_mul (x y : ∀ n, G n) :
    UltraGroup.mk x * UltraGroup.mk y = UltraGroup.mk fun n ↦ x n * y n := rfl

@[simp] theorem UltraGroup.mk_inv (x : ∀ n, G n) :
    (UltraGroup.mk x)⁻¹ = UltraGroup.mk fun n ↦ (x n)⁻¹ := rfl

end GroupStructure

/-- Internal subset of `UltraGroup G` defined by a sequence of sets `B n ⊆ G n`. -/
def ultraSet {G : ℕ → Type 0} (B : ∀ n : ℕ, Set (G n)) : Set (UltraGroup G) :=
  {g | Quotient.lift (fun x : ∀ n, G n ↦ ∀ᶠ n in (ultraFilter : Filter ℕ), x n ∈ B n)
    (fun _ _ h ↦ propext ⟨fun hx ↦ (h.and hx).mono fun _ ⟨h1, h2⟩ ↦ h1 ▸ h2,
      fun hy ↦ (h.and hy).mono fun _ ⟨h1, h2⟩ ↦ h1.symm ▸ h2⟩) g}

@[simp] theorem mem_ultraSet_mk {G : ℕ → Type 0} (B : ∀ n, Set (G n)) (x : ∀ n, G n) :
    UltraGroup.mk x ∈ ultraSet B ↔ ∀ᶠ n in (ultraFilter : Filter ℕ), x n ∈ B n :=
  Iff.rfl

@[simp] theorem ultraSet_empty {G : ℕ → Type 0} :
    ultraSet (fun n ↦ (∅ : Set (G n))) = ∅ := by
  ext g
  obtain ⟨x, rfl⟩ := UltraGroup.mk_surjective g
  simp only [mem_ultraSet_mk, Set.mem_empty_iff_false, iff_false]
  intro h
  exact (h.exists).elim fun _ hn ↦ hn

theorem ultraSet_inter {G : ℕ → Type 0} (B C : ∀ n, Set (G n)) :
    ultraSet (fun n ↦ B n ∩ C n) = ultraSet B ∩ ultraSet C := by
  ext g
  obtain ⟨x, rfl⟩ := UltraGroup.mk_surjective g
  simp only [mem_ultraSet_mk, Set.mem_inter_iff, Filter.eventually_and]

theorem ultraSet_union {G : ℕ → Type 0} (B C : ∀ n, Set (G n)) :
    ultraSet (fun n ↦ B n ∪ C n) = ultraSet B ∪ ultraSet C := by
  ext g
  obtain ⟨x, rfl⟩ := UltraGroup.mk_surjective g
  simp only [mem_ultraSet_mk, Set.mem_union]
  exact Ultrafilter.eventually_or

theorem ultraSet_iInter_finset {G : ℕ → Type 0} {ι : Type*} (s : Finset ι)
    (B : ι → ∀ n, Set (G n)) :
    ultraSet (fun n ↦ ⋂ i ∈ s, B i n) = ⋂ i ∈ s, ultraSet (B i) := by
  ext g
  obtain ⟨x, rfl⟩ := UltraGroup.mk_surjective g
  simp only [mem_ultraSet_mk, Set.mem_iInter]
  exact Filter.eventually_all_finset s

theorem ultraSet_iUnion_finset {G : ℕ → Type 0} {ι : Type*} (s : Finset ι)
    (B : ι → ∀ n, Set (G n)) :
    ultraSet (fun n ↦ ⋃ i ∈ s, B i n) = ⋃ i ∈ s, ultraSet (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 : (fun n ↦ ⋃ i ∈ insert a t, B i n) =
        fun n ↦ B a n ∪ ⋃ i ∈ t, B i n := by
      funext n; ext y; simp
    rw [h1, ultraSet_union, ih]
    ext y; simp

theorem ultraSet_subset_of_eventually {G : ℕ → Type 0} {B C : ∀ n, Set (G n)}
    (h : ∀ᶠ n in (ultraFilter : Filter ℕ), B n ⊆ C n) :
    ultraSet B ⊆ ultraSet C := by
  intro g hg
  obtain ⟨x, rfl⟩ := UltraGroup.mk_surjective g
  exact (h.and hg).mono fun _ ⟨hsub, hxB⟩ ↦ hsub hxB

theorem ultraSet_nonempty_iff {G : ℕ → Type 0} [∀ n, Nonempty (G n)] (B : ∀ n, Set (G n)) :
    (ultraSet B).Nonempty ↔ ∀ᶠ n in (ultraFilter : Filter ℕ), (B n).Nonempty := by
  classical
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨x, rfl⟩ := UltraGroup.mk_surjective g
    exact hg.mono fun n hn ↦ ⟨x n, hn⟩
  · intro h
    let x : ∀ n, G n := fun n ↦
      if hne : (B n).Nonempty then hne.choose else Classical.arbitrary (G n)
    refine ⟨UltraGroup.mk x, h.mono fun n hne ↦ ?_⟩
    simp only [x, dite_eq_left hne]
    exact hne.choose_spec

theorem ultraSet_subset_iff {G : ℕ → Type 0} [∀ n, Nonempty (G n)] {B C : ∀ n, Set (G n)} :
    ultraSet B ⊆ ultraSet C ↔ ∀ᶠ n in (ultraFilter : Filter ℕ), B n ⊆ C n := by
  classical
  refine ⟨fun hsub ↦ ?_, ultraSet_subset_of_eventually⟩
  by_contra hnot
  have hdiff : ∀ᶠ n in (ultraFilter : Filter ℕ), ¬ (B n ⊆ C n) :=
    Ultrafilter.eventually_not.mpr hnot
  have hne : ∀ᶠ n in (ultraFilter : Filter ℕ), (B n \ C n).Nonempty :=
    hdiff.mono fun _ hn ↦ Set.not_subset.mp hn |> fun ⟨a, haB, haC⟩ ↦ ⟨a, haB, haC⟩
  obtain ⟨g, hg⟩ := (ultraSet_nonempty_iff (fun n ↦ B n \ C n)).mpr hne
  obtain ⟨x, rfl⟩ := UltraGroup.mk_surjective g
  have hxB : UltraGroup.mk x ∈ ultraSet B := hg.mono fun _ h ↦ h.1
  have hxC : UltraGroup.mk x ∈ ultraSet C := hsub hxB
  have hbot : ∀ᶠ n in (ultraFilter : Filter ℕ), False :=
    (hg.and hxC).mono fun _ ⟨⟨_, hnC⟩, hC⟩ ↦ hnC hC
  exact (hbot.exists).elim fun _ hf ↦ hf

section InternalAlgebra

variable {G : ℕ → Type 0} [∀ n, Group (G n)]

theorem ultraSet_inv (B : ∀ n, Set (G n)) :
    ultraSet (fun n ↦ (B n)⁻¹) = (ultraSet B)⁻¹ := by
  ext g
  obtain ⟨x, rfl⟩ := UltraGroup.mk_surjective g
  simp only [mem_ultraSet_mk, Set.mem_inv, UltraGroup.mk_inv]

theorem ultraSet_mul (B C : ∀ n, Set (G n)) :
    ultraSet (fun n ↦ B n * C n) = ultraSet B * ultraSet C := by
  classical
  ext g
  obtain ⟨x, rfl⟩ := UltraGroup.mk_surjective g
  constructor
  · intro hx
    let a : ∀ n, G n := fun n ↦
      if h : ∃ b ∈ B n, ∃ c ∈ C n, b * c = x n then h.choose else 1
    let c : ∀ n, G n := fun n ↦
      if h : ∃ b ∈ B n, ∃ c ∈ C n, b * c = x n then h.choose_spec.2.choose else 1
    have ha : UltraGroup.mk a ∈ ultraSet B := hx.mono fun n hn ↦ by
      have h : ∃ b ∈ B n, ∃ c ∈ C n, b * c = x n := Set.mem_mul.mp hn
      simp only [a, dite_eq_left h]
      exact h.choose_spec.1
    have hc : UltraGroup.mk c ∈ ultraSet C := hx.mono fun n hn ↦ by
      have h : ∃ b ∈ B n, ∃ c ∈ C n, b * c = x n := Set.mem_mul.mp hn
      simp only [c, dite_eq_left h]
      exact h.choose_spec.2.choose_spec.1
    refine ⟨UltraGroup.mk a, ha, UltraGroup.mk c, hc, ?_⟩
    change UltraGroup.mk a * UltraGroup.mk c = UltraGroup.mk x
    rw [UltraGroup.mk_mul, UltraGroup.mk_eq_mk_iff]
    exact hx.mono fun n hn ↦ by
      have h : ∃ b ∈ B n, ∃ c ∈ C n, b * c = x n := Set.mem_mul.mp hn
      simp only [a, c, dite_eq_left h]
      exact h.choose_spec.2.choose_spec.2
  · rintro ⟨u, hu, v, hv, hEq⟩
    obtain ⟨y, rfl⟩ := UltraGroup.mk_surjective u
    obtain ⟨z, rfl⟩ := UltraGroup.mk_surjective v
    change UltraGroup.mk y * UltraGroup.mk z = UltraGroup.mk x at hEq
    rw [UltraGroup.mk_mul, UltraGroup.mk_eq_mk_iff] at hEq
    exact (hu.and (hv.and hEq)).mono fun n ⟨hyn, hzn, hn⟩ ↦
      hn ▸ Set.mul_mem_mul hyn hzn

theorem ultraSet_pow (B : ∀ n, Set (G n)) (k : ℕ) :
    ultraSet (fun n ↦ B n ^ k) = (ultraSet B) ^ k := by
  induction k with
  | zero =>
    ext g
    obtain ⟨x, rfl⟩ := UltraGroup.mk_surjective g
    simp only [pow_zero, mem_ultraSet_mk, Set.mem_one, ← UltraGroup.mk_one,
      UltraGroup.mk_eq_mk_iff]
  | succ k ih =>
    have h1 : (fun n ↦ B n ^ (k + 1)) = fun n ↦ B n ^ k * B n := by
      funext n; rw [pow_succ]
    rw [h1, ultraSet_mul, ih, pow_succ]

theorem ultraSet_smul (a : ∀ n, G n) (B : ∀ n, Set (G n)) :
    ultraSet (fun n ↦ a n • B n) = UltraGroup.mk a • ultraSet B := by
  have h1 : (fun n ↦ a n • B n) = fun n ↦ ({a n} : Set (G n)) * B n := by
    funext n; rw [Set.singleton_mul]; rfl
  have h2 : ultraSet (fun n ↦ ({a n} : Set (G n))) = {UltraGroup.mk a} := by
    ext g
    obtain ⟨x, rfl⟩ := UltraGroup.mk_surjective g
    simp only [mem_ultraSet_mk, Set.mem_singleton_iff, UltraGroup.mk_eq_mk_iff]
  rw [h1, ultraSet_mul, h2, Set.singleton_mul]
  rfl

/-- **Countable saturation** of `UltraGroup`: any sequence of internal sets with the finite
intersection property has nonempty total intersection. -/
theorem iInter_ultraSet_nonempty (B : ℕ → ∀ n, Set (G n))
    (hfip : ∀ m : ℕ, (⋂ j ≤ m, ultraSet (B j)).Nonempty) :
    (⋂ j : ℕ, ultraSet (B j)).Nonempty := by
  classical
  have hfin : ∀ m : ℕ, ∀ᶠ n in (ultraFilter : Filter ℕ), (⋂ j ≤ m, B j n).Nonempty := by
    intro m
    rcases hfip m with ⟨g, hg⟩
    have hEq : (⋂ j ≤ m, ultraSet (B j)) = ultraSet (fun n ↦ ⋂ j ≤ m, B j n) := by
      have h1 : (⋂ j ≤ m, ultraSet (B j)) = ⋂ j ∈ Finset.range (m + 1), ultraSet (B j) := by
        ext y; simp
      have h2 : (fun n ↦ ⋂ j ≤ m, B j n) = fun n ↦ ⋂ j ∈ Finset.range (m + 1), B j n := by
        funext n; ext y; simp
      rw [h1, h2, ultraSet_iInter_finset]
    rw [hEq] at hg
    exact (ultraSet_nonempty_iff _).mp ⟨g, hg⟩
  let good : ℕ → Finset ℕ := fun n ↦
    (Finset.range (n + 1)).filter fun m ↦ (⋂ j ≤ m, B j n).Nonempty
  let x : ∀ n, G n := fun n ↦
    if h : (good n).Nonempty then
      have hne : (⋂ j ≤ (good n).max' h, B j n).Nonempty :=
        (Finset.mem_filter.mp ((good n).max'_mem h)).2
      hne.choose
    else 1
  refine ⟨UltraGroup.mk x, Set.mem_iInter.mpr fun k ↦ ?_⟩
  rw [mem_ultraSet_mk]
  have hge : ∀ᶠ n in (ultraFilter : Filter ℕ), k ≤ n :=
    Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop k)
  exact (hge.and (hfin k)).mono fun n ⟨hkn, hne_k⟩ ↦ by
    have hk_mem : k ∈ good n := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne_k⟩
    have hgn : (good n).Nonempty := ⟨k, hk_mem⟩
    have hk_le : k ≤ (good n).max' hgn := Finset.le_max' (good n) k hk_mem
    have hx_mem : x n ∈ ⋂ j ≤ (good n).max' hgn, B j n := by
      simp only [x, dite_eq_left hgn]
      exact (Finset.mem_filter.mp ((good n).max'_mem hgn)).2.choose_spec
    exact Set.mem_iInter.mp (Set.mem_iInter.mp hx_mem k) hk_le

omit [∀ n, Group (G n)] in
/-- Uniformly bounded finite internal sets remain finite of the same cardinality in `UltraGroup`. -/
theorem finite_ultraSet_of_ncard_le {X : ∀ n, Set (G n)} (M : ℕ)
    (hX : ∀ᶠ n in (ultraFilter : Filter ℕ), (X n).Finite ∧ (X n).ncard ≤ M) :
    (ultraSet X).Finite ∧ (ultraSet X).ncard ≤ M := by
  induction M generalizing X with
  | zero =>
    have hempty : ultraSet X = ∅ := by
      ext g
      obtain ⟨x, rfl⟩ := UltraGroup.mk_surjective g
      simp only [mem_ultraSet_mk, Set.mem_empty_iff_false, iff_false]
      intro hx
      have hbot : ∀ᶠ n in (ultraFilter : Filter ℕ), False :=
        (hX.and hx).mono fun n ⟨⟨hfin, hcard⟩, hxn⟩ ↦ by
          have hpos : 0 < (X n).ncard := (Set.ncard_pos hfin).mpr ⟨x n, hxn⟩
          omega
      exact (hbot.exists).elim fun _ hf ↦ hf
    rw [hempty]
    exact ⟨Set.finite_empty, by simp⟩
  | succ M ih =>
    by_cases hne : (ultraSet X).Nonempty
    · rcases hne with ⟨g, hg⟩
      obtain ⟨a, rfl⟩ := UltraGroup.mk_surjective g
      let X' : ∀ n, Set (G n) := fun n ↦ X n \ {a n}
      have hX' : ∀ᶠ n in (ultraFilter : Filter ℕ), (X' n).Finite ∧ (X' n).ncard ≤ M :=
        (hX.and hg).mono fun n ⟨⟨hfin, hcard⟩, han⟩ ↦ by
          refine ⟨hfin.sdiff, ?_⟩
          have h1 : (X' n).ncard + 1 = (X n).ncard := by
            have hins : insert (a n) (X' n) = X n := Set.insert_sdiff_singleton.trans
              (Set.insert_eq_of_mem han)
            rw [← hins, Set.ncard_insert_of_notMem (by simp) hfin.sdiff]
          omega
      obtain ⟨hfin', hcard'⟩ := ih hX'
      have hEq : ultraSet X = insert (UltraGroup.mk a) (ultraSet X') := by
        ext u
        obtain ⟨y, rfl⟩ := UltraGroup.mk_surjective u
        simp only [mem_ultraSet_mk, Set.mem_insert_iff, UltraGroup.mk_eq_mk_iff]
        constructor
        · intro hy
          by_cases hya : ∀ᶠ n in (ultraFilter : Filter ℕ), y n = a n
          · exact Or.inl hya
          · refine Or.inr ?_
            have hne' : ∀ᶠ n in (ultraFilter : Filter ℕ), y n ≠ a n :=
              Ultrafilter.eventually_not.mpr hya
            exact (hy.and hne').mono fun n ⟨h1, h2⟩ ↦ ⟨h1, h2⟩
        · rintro (hya | hy')
          · exact (hya.and hg).mono fun n ⟨h1, h2⟩ ↦ h1.symm ▸ h2
          · exact hy'.mono fun n h ↦ h.1
      rw [hEq]
      refine ⟨hfin'.insert _, ?_⟩
      exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right hcard' 1)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨Set.finite_empty, by simp⟩

end InternalAlgebra
end UltraGroup

/-! ### Locally Compact Ultraproduct Model of a Sequence of Approximate Subgroups -/

section ApproxSeqModel

/-- A sequence of finite `K`-approximate subgroups `A n ⊆ G n` in `Type 0`, bundled with a uniform
conjugation-invariant Sanders chain `S i n` and covering bounds `M i`. -/
structure ApproxSeq where
  /-- Approximation constant `K ≥ 1`. -/
  K : ℝ
  /-- Lower bound `1 ≤ K`. -/
  hK : 1 ≤ K
  /-- Ambient group sequence in `Type 0`. -/
  G : ℕ → Type 0
  /-- Group instance on each `G n`. -/
  instGroup : ∀ n, Group (G n)
  /-- Approximate subgroup sequence `A n ⊆ G n`. -/
  A : ∀ n, Set (G n)
  /-- Finiteness of each `A n`. -/
  hAfin : ∀ n, (A n).Finite
  /-- `K`-approximate subgroup hypothesis for each `A n`. -/
  hA : ∀ n, IsApproximateSubgroup K (A n)
  /-- Uniform translate-covering bounds for the Sanders chain. -/
  M : ℕ → ℝ
  /-- Lower bound `1 ≤ M i`. -/
  hM : ∀ i, 1 ≤ M i
  /-- Descending conjugation-invariant Sanders chain `S i n ⊆ A n ^ 4`. -/
  S : ℕ → ∀ n, Set (G n)
  /-- Base level `S 0 n = A n ^ 4`. -/
  hS0 : ∀ n, S 0 n = A n ^ 4
  /-- Finiteness, identity membership, symmetry, and containment in `A n ^ 4`. -/
  hSprops : ∀ i n, (S i n).Finite ∧ (1 : G n) ∈ S i n ∧ (S i n)⁻¹ = S i n ∧ S i n ⊆ A n ^ 4
  /-- Fourfold-power descent `S (i + 1) n ^ 4 ⊆ S i n`. -/
  hSstep : ∀ i n, S (i + 1) n ^ 4 ⊆ S i n
  /-- Conjugation control `a * x * a⁻¹ ∈ S i n` for `a ∈ A n`, `x ∈ S (i + 1) n`. -/
  hSconj : ∀ i n, ∀ a ∈ A n, ∀ x ∈ S (i + 1) n, a * x * a⁻¹ ∈ S i n
  /-- Uniform translate covering `A n ⊆ X * S i n` with `X ⊆ A n` and `|X| ≤ M i`. -/
  hScov : ∀ i n, ∃ X : Set (G n), X.Finite ∧ X ⊆ A n ∧ (X.ncard : ℝ) ≤ M i ∧ A n ⊆ X * S i n

attribute [instance] ApproxSeq.instGroup

/-- Construct an `ApproxSeq` from any sequence of finite `K`-approximate subgroups using
`Group.exists_sandersChain`. -/
noncomputable def ApproxSeq.ofApproxSubgroups {K : ℝ} (hK : 1 ≤ K)
    (G : ℕ → Type 0) [inst : ∀ n, Group (G n)] (A : ∀ n, Set (G n))
    (hAfin : ∀ n, (A n).Finite) (hA : ∀ n, IsApproximateSubgroup K (A n)) : ApproxSeq :=
  let hch := exists_sandersChain hK
  let M := Classical.choose hch
  let hMspec := Classical.choose_spec hch
  let hS := fun n ↦ hMspec.2 (hAfin n) (hA n)
  { K := K
    hK := hK
    G := G
    instGroup := inst
    A := A
    hAfin := hAfin
    hA := hA
    M := M
    hM := hMspec.1
    S := fun i n ↦ Classical.choose (hS n) i
    hS0 := fun n ↦ (Classical.choose_spec (hS n)).1
    hSprops := fun i n ↦ (Classical.choose_spec (hS n)).2.1 i
    hSstep := fun i n ↦ (Classical.choose_spec (hS n)).2.2.1 i
    hSconj := fun i n ↦ (Classical.choose_spec (hS n)).2.2.2.1 i
    hScov := fun i n ↦ (Classical.choose_spec (hS n)).2.2.2.2 i }

namespace ApproxSeq

variable (seq : ApproxSeq)

/-- The bounded subgroup `⋃ m, (A*)^m ≤ UltraGroup seq.G`. -/
def boundedSubgroup : Subgroup (UltraGroup seq.G) where
  carrier := ⋃ m : ℕ, (ultraSet seq.A) ^ m
  one_mem' := Set.mem_iUnion.mpr ⟨0, by simp⟩
  mul_mem' := fun {a b} ha hb ↦ by
    rcases Set.mem_iUnion.mp ha with ⟨m, hm⟩
    rcases Set.mem_iUnion.mp hb with ⟨k, hk⟩
    exact Set.mem_iUnion.mpr ⟨m + k, by rw [pow_add]; exact Set.mul_mem_mul hm hk⟩
  inv_mem' := fun {a} ha ↦ by
    rcases Set.mem_iUnion.mp ha with ⟨m, hm⟩
    refine Set.mem_iUnion.mpr ⟨m, ?_⟩
    have hAinv : (ultraSet seq.A)⁻¹ = ultraSet seq.A := by
      rw [← ultraSet_inv]
      congr 1; funext n; exact (seq.hA n).inv_eq_self
    have hpowinv : ((ultraSet seq.A) ^ m)⁻¹ = (ultraSet seq.A) ^ m := by
      rw [← inv_pow, hAinv]
    rwa [← hpowinv, Set.inv_mem_inv]

@[simp] theorem mem_boundedSubgroup_iff {g : UltraGroup seq.G} :
    g ∈ seq.boundedSubgroup ↔ ∃ m : ℕ, g ∈ (ultraSet seq.A) ^ m :=
  Set.mem_iUnion

theorem ultraSet_S_antitone {i j : ℕ} (hij : i ≤ j) :
    ultraSet (seq.S j) ⊆ ultraSet (seq.S i) := by
  have hstep : ∀ k : ℕ, ultraSet (seq.S (k + 1)) ⊆ ultraSet (seq.S k) := fun k ↦
    ultraSet_subset_of_eventually (Filter.Eventually.of_forall fun n ↦
      (Set.subset_pow (seq.hSprops (k + 1) n).2.1 (by decide : 4 ≠ 0)).trans (seq.hSstep k n))
  induction hij with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact (hstep _).trans ih

theorem ultraSet_S_pow_four_subset (i : ℕ) :
    (ultraSet (seq.S (i + 1))) ^ 4 ⊆ ultraSet (seq.S i) := by
  rw [← ultraSet_pow]
  exact ultraSet_subset_of_eventually (Filter.Eventually.of_forall fun n ↦ seq.hSstep i n)

theorem ultraSet_S_sq_subset (i : ℕ) :
    (ultraSet (seq.S (i + 1))) ^ 2 ⊆ ultraSet (seq.S i) := by
  have h1 : (1 : UltraGroup seq.G) ∈ ultraSet (seq.S (i + 1)) :=
    Filter.Eventually.of_forall fun n ↦ (seq.hSprops (i + 1) n).2.1
  exact (Set.pow_subset_pow_right h1 (by decide : 2 ≤ 4)).trans (seq.ultraSet_S_pow_four_subset i)

theorem ultraSet_S_inv (i : ℕ) : (ultraSet (seq.S i))⁻¹ = ultraSet (seq.S i) := by
  rw [← ultraSet_inv]
  congr 1; funext n; exact (seq.hSprops i n).2.2.1

theorem ultraSet_S_conj_pow {m i : ℕ} {g x : UltraGroup seq.G}
    (hg : g ∈ (ultraSet seq.A) ^ m) (hx : x ∈ ultraSet (seq.S (i + m))) :
    g * x * g⁻¹ ∈ ultraSet (seq.S i) := by
  induction m generalizing i g x with
  | zero =>
    rw [pow_zero, Set.mem_one] at hg
    subst hg
    simpa using hx
  | succ m ih =>
    rw [pow_succ'] at hg
    rcases Set.mem_mul.mp hg with ⟨a, ha, g', hg', rfl⟩
    have hinner : g' * x * g'⁻¹ ∈ ultraSet (seq.S (i + 1)) := by
      have hidx : i + 1 + m = i + (m + 1) := by omega
      exact ih hg' (hidx ▸ hx)
    have houter : a * (g' * x * g'⁻¹) * a⁻¹ ∈ ultraSet (seq.S i) := by
      obtain ⟨fa, rfl⟩ := UltraGroup.mk_surjective a
      obtain ⟨fy, hfy⟩ := UltraGroup.mk_surjective (g' * x * g'⁻¹)
      rw [← hfy] at hinner ⊢
      rw [UltraGroup.mk_mul, UltraGroup.mk_inv, UltraGroup.mk_mul, mem_ultraSet_mk]
      exact (ha.and hinner).mono fun n ⟨han, hyn⟩ ↦ seq.hSconj i n (fa n) han (fy n) hyn
    have hEq : a * g' * x * (a * g')⁻¹ = a * (g' * x * g'⁻¹) * a⁻¹ := by group
    rwa [hEq]

/-- The infinitesimal kernel subgroup `Γ = ⋂ i, S* i ≤ boundedSubgroup`. -/
def kernelSubgroup : Subgroup seq.boundedSubgroup where
  carrier := {g | ∀ i : ℕ, g.val ∈ ultraSet (seq.S i)}
  one_mem' := fun i ↦ Filter.Eventually.of_forall fun n ↦ (seq.hSprops i n).2.1
  mul_mem' := fun {a b} ha hb i ↦
    seq.ultraSet_S_sq_subset i (by rw [sq]; exact Set.mul_mem_mul (ha (i + 1)) (hb (i + 1)))
  inv_mem' := fun {a} ha i ↦ by
    have h1 : a.val⁻¹ ∈ (ultraSet (seq.S i))⁻¹ := Set.inv_mem_inv.mpr (ha i)
    rwa [seq.ultraSet_S_inv i] at h1

instance instNormalKernelSubgroup : seq.kernelSubgroup.Normal where
  conj_mem := fun x hx g i ↦ by
    rcases (seq.mem_boundedSubgroup_iff).mp g.property with ⟨m, hm⟩
    exact seq.ultraSet_S_conj_pow hm (hx (i + m))

/-- The locally compact Hausdorff topological group model `L = boundedSubgroup ⧸ kernelSubgroup`. -/
def Model : Type 0 := seq.boundedSubgroup ⧸ seq.kernelSubgroup

instance instGroupModel : Group seq.Model :=
  QuotientGroup.Quotient.group seq.kernelSubgroup

/-- Canonical quotient homomorphism `π : boundedSubgroup →* Model`. -/
def proj : seq.boundedSubgroup →* seq.Model :=
  QuotientGroup.mk' seq.kernelSubgroup

theorem proj_surjective : Function.Surjective seq.proj :=
  QuotientGroup.mk'_surjective seq.kernelSubgroup

theorem proj_eq_one_iff {g : seq.boundedSubgroup} :
    seq.proj g = 1 ↔ g ∈ seq.kernelSubgroup :=
  QuotientGroup.eq_one_iff g

/-- Lift of an internal set `E` bounded in some `(A*)^m` into `seq.boundedSubgroup`. -/
def boundedSet (E : ∀ n, Set (seq.G n)) : Set seq.boundedSubgroup :=
  {g : seq.boundedSubgroup | g.val ∈ ultraSet E}

/-- Projected Sanders neighborhood `U_i = π(S* i) ⊆ seq.Model`. -/
def nbhd (i : ℕ) : Set seq.Model :=
  seq.proj '' seq.boundedSet (seq.S i)

theorem one_mem_nbhd (i : ℕ) : (1 : seq.Model) ∈ seq.nbhd i :=
  ⟨1, Filter.Eventually.of_forall fun n ↦ (seq.hSprops i n).2.1, map_one seq.proj⟩

theorem nbhd_antitone {i j : ℕ} (hij : i ≤ j) : seq.nbhd j ⊆ seq.nbhd i :=
  Set.image_mono fun _ hg ↦ seq.ultraSet_S_antitone hij hg

theorem nbhd_inv (i : ℕ) : (seq.nbhd i)⁻¹ = seq.nbhd i := by
  ext x
  simp only [Set.mem_inv, nbhd, boundedSet, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, hg, hEq⟩
    refine ⟨g⁻¹, ?_, by rw [map_inv, hEq, inv_inv]⟩
    have h1 : g.val⁻¹ ∈ (ultraSet (seq.S i))⁻¹ := Set.inv_mem_inv.mpr hg
    rwa [seq.ultraSet_S_inv i] at h1
  · rintro ⟨g, hg, hEq⟩
    refine ⟨g⁻¹, ?_, by rw [map_inv, hEq]⟩
    have h1 : g.val⁻¹ ∈ (ultraSet (seq.S i))⁻¹ := Set.inv_mem_inv.mpr hg
    rwa [seq.ultraSet_S_inv i] at h1

theorem nbhd_mul_subset (i : ℕ) : seq.nbhd (i + 1) * seq.nbhd (i + 1) ⊆ seq.nbhd i := by
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  refine ⟨a * b, ?_, map_mul seq.proj a b⟩
  exact seq.ultraSet_S_sq_subset i (by rw [sq]; exact Set.mul_mem_mul ha hb)

theorem mem_boundedSubgroup_of_mem_ultraSet_S {i : ℕ} {s : UltraGroup seq.G}
    (hs : s ∈ ultraSet (seq.S i)) : s ∈ seq.boundedSubgroup := by
  refine (seq.mem_boundedSubgroup_iff).mpr ⟨4, ?_⟩
  rw [← ultraSet_pow]
  exact ultraSet_subset_of_eventually (Filter.Eventually.of_forall fun n ↦
    (seq.hSprops i n).2.2.2) hs

/-- Group filter basis on `seq.Model` generated by `{nbhd i | i : ℕ}`. -/
@[instance_reducible]
def filterBasis : GroupFilterBasis seq.Model where
  sets := Set.range seq.nbhd
  nonempty := ⟨seq.nbhd 0, 0, rfl⟩
  inter_sets := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact ⟨seq.nbhd (max i j), ⟨max i j, rfl⟩,
      Set.subset_inter (seq.nbhd_antitone (le_max_left i j))
        (seq.nbhd_antitone (le_max_right i j))⟩
  one' := by rintro _ ⟨i, rfl⟩; exact seq.one_mem_nbhd i
  mul' := by rintro _ ⟨i, rfl⟩; exact ⟨seq.nbhd (i + 1), ⟨i + 1, rfl⟩, seq.nbhd_mul_subset i⟩
  inv' := by
    rintro _ ⟨i, rfl⟩
    refine ⟨seq.nbhd i, ⟨i, rfl⟩, fun x hx ↦ ?_⟩
    change x⁻¹ ∈ seq.nbhd i
    rw [← Set.mem_inv, seq.nbhd_inv i]
    exact hx
  conj' := by
    rintro x₀ _ ⟨i, rfl⟩
    obtain ⟨g, rfl⟩ := seq.proj_surjective x₀
    rcases (seq.mem_boundedSubgroup_iff).mp g.property with ⟨m, hm⟩
    refine ⟨seq.nbhd (i + m), ⟨i + m, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    change seq.proj g * seq.proj y * (seq.proj g)⁻¹ ∈ seq.nbhd i
    refine ⟨g * y * g⁻¹, seq.ultraSet_S_conj_pow hm hy, ?_⟩
    simp [map_mul, map_inv]

/-- Topology on `seq.Model` induced by `seq.filterBasis`. -/
instance instTopologicalSpaceModel : TopologicalSpace seq.Model :=
  seq.filterBasis.topology

/-- `seq.Model` is a topological group. -/
instance instIsTopologicalGroupModel : IsTopologicalGroup seq.Model :=
  seq.filterBasis.isTopologicalGroup

theorem nhds_one_hasBasis_nbhd :
    HasBasis (nhds (1 : seq.Model)) (fun _ : ℕ ↦ True) seq.nbhd := by
  have hb := seq.filterBasis.nhds_one_hasBasis
  refine ⟨fun s ↦ ?_⟩
  rw [hb.mem_iff]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hsub⟩; exact ⟨i, trivial, hsub⟩
  · rintro ⟨i, -, hsub⟩; exact ⟨seq.nbhd i, ⟨i, rfl⟩, hsub⟩

theorem nhds_hasBasis_nbhd (x : seq.Model) :
    HasBasis (nhds x) (fun _ : ℕ ↦ True) (fun i ↦ x • seq.nbhd i) := by
  have hb := seq.filterBasis.nhds_hasBasis x
  refine ⟨fun s ↦ ?_⟩
  rw [hb.mem_iff]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hsub⟩; exact ⟨i, trivial, hsub⟩
  · rintro ⟨i, -, hsub⟩; exact ⟨seq.nbhd i, ⟨i, rfl⟩, hsub⟩

theorem nbhd_mem_nhds_one (i : ℕ) : seq.nbhd i ∈ nhds (1 : seq.Model) :=
  seq.nhds_one_hasBasis_nbhd.mem_of_mem trivial

/-- `seq.Model` is Hausdorff (`T2Space`). -/
instance instT2SpaceModel : T2Space seq.Model := by
  rw [seq.filterBasis.t2Space_iff_sInter_subset rfl]
  intro x hx
  rw [Set.mem_singleton_iff]
  obtain ⟨g, rfl⟩ := seq.proj_surjective x
  rw [seq.proj_eq_one_iff]
  intro i
  have hmem : seq.proj g ∈ seq.nbhd (i + 1) :=
    Set.mem_sInter.mp hx (seq.nbhd (i + 1)) ⟨i + 1, rfl⟩
  rcases hmem with ⟨s, hs, hEq⟩
  have hker : s⁻¹ * g ∈ seq.kernelSubgroup := by
    rw [← seq.proj_eq_one_iff, map_mul, map_inv, hEq, inv_mul_cancel]
  have h1 : g.val = s.val * (s⁻¹ * g).val := by
    change g.val = s.val * (s.val⁻¹ * g.val); group
  rw [h1]
  exact seq.ultraSet_S_sq_subset i (by rw [sq]; exact Set.mul_mem_mul hs (hker (i + 1)))

/-- `seq.Model` is first-countable (`FirstCountableTopology`). -/
instance instFirstCountableTopologyModel : FirstCountableTopology seq.Model where
  nhds_generated_countable x := (seq.nhds_hasBasis_nbhd x).isCountablyGenerated

/-- Every bounded power `(A*)^m` is covered by finitely many left translates of `S* i`. -/
theorem exists_finset_cover_pow (m i : ℕ) :
    ∃ F : Finset seq.boundedSubgroup,
      (ultraSet seq.A) ^ m ⊆ ⋃ x ∈ F, x.val • ultraSet (seq.S i) := by
  classical
  have hcov_n : ∀ n : ℕ, ∃ Y : Set (seq.G n), Y.Finite ∧
      (Y.ncard : ℝ) ≤ seq.K ^ m * seq.M i ∧ seq.A n ^ m ⊆ Y * seq.S i n := by
    intro n
    have hAm_cov : ∃ X : Set (seq.G n), X.Finite ∧ (X.ncard : ℝ) ≤ seq.K ^ m ∧
        seq.A n ^ m ⊆ X * seq.A n := by
      cases m with
      | zero =>
        refine ⟨{1}, Set.finite_singleton 1, ?_, ?_⟩
        · simp
        · intro y hy
          rw [pow_zero, Set.mem_one] at hy
          subst hy
          exact ⟨1, Set.mem_singleton 1, 1, (seq.hA n).one_mem, mul_one 1⟩
      | succ k =>
        obtain ⟨-, -, -, X₀, hX₀fin, hX₀card, hX₀cov⟩ :=
          (isApproximateSubgroup_iff_exists_finite.mp (seq.hA n))
        have hpow_cov : seq.A n ^ (k + 1) ⊆ X₀ ^ k * seq.A n :=
          pow_subset_pow_mul_of_mul_self_subset hX₀cov (Nat.succ_pos k)
        have hX₀k_fin : (X₀ ^ k).Finite := by
          rw [← cayleyBall_def]; exact finite_cayleyBall hX₀fin k
        have hX₀k_card : ((X₀ ^ k).ncard : ℝ) ≤ seq.K ^ (k + 1) := by
          have hpow_le : (X₀ ^ k).ncard ≤ X₀.ncard ^ k := by
            let FX₀ := hX₀fin.toFinset
            calc (X₀ ^ k).ncard = (↑(FX₀ ^ k) : Set (seq.G n)).ncard := by
                  rw [Finset.coe_pow, hX₀fin.coe_toFinset]
              _ ≤ FX₀.card ^ k := by rw [Set.ncard_coe_finset]; exact Finset.card_pow_le
              _ = X₀.ncard ^ k := by rw [← Set.ncard_coe_finset, hX₀fin.coe_toFinset]
          have h1 : ((X₀ ^ k).ncard : ℝ) ≤ (X₀.ncard : ℝ) ^ k := by exact_mod_cast hpow_le
          have h2 : (X₀.ncard : ℝ) ^ k ≤ seq.K ^ k :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hX₀card k
          have h3 : seq.K ^ k ≤ seq.K ^ (k + 1) := by
            rw [pow_succ]
            exact le_mul_of_one_le_right (pow_nonneg (by linarith [seq.hK]) k) seq.hK
          exact h1.trans (h2.trans h3)
        exact ⟨X₀ ^ k, hX₀k_fin, hX₀k_card, hpow_cov⟩
    obtain ⟨X, hXfin, hXcard, hAm⟩ := hAm_cov
    obtain ⟨Z, hZfin, -, hZcard, hAZ⟩ := seq.hScov i n
    refine ⟨X * Z, hXfin.mul hZfin, ?_, ?_⟩
    · have hmul_le : (X * Z).ncard ≤ X.ncard * Z.ncard := by
        let FX := hXfin.toFinset
        let FZ := hZfin.toFinset
        calc (X * Z).ncard = (↑(FX * FZ) : Set (seq.G n)).ncard := by
              rw [Finset.coe_mul, hXfin.coe_toFinset, hZfin.coe_toFinset]
          _ ≤ FX.card * FZ.card := by rw [Set.ncard_coe_finset]; exact Finset.card_mul_le
          _ = X.ncard * Z.ncard := by
              rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset,
                hXfin.coe_toFinset, hZfin.coe_toFinset]
      calc ((X * Z).ncard : ℝ) ≤ (X.ncard : ℝ) * (Z.ncard : ℝ) := by exact_mod_cast hmul_le
        _ ≤ seq.K ^ m * seq.M i :=
            mul_le_mul hXcard hZcard (Nat.cast_nonneg _) (pow_nonneg (by linarith [seq.hK]) m)
    · calc seq.A n ^ m ⊆ X * seq.A n := hAm
        _ ⊆ X * (Z * seq.S i n) := Set.mul_subset_mul_left hAZ
        _ = (X * Z) * seq.S i n := (mul_assoc _ _ _).symm
  let Y : ∀ n, Set (seq.G n) := fun n ↦ Classical.choose (hcov_n n)
  let N : ℕ := Nat.ceil (seq.K ^ m * seq.M i)
  have hYbd : ∀ᶠ n in (ultraFilter : Filter ℕ), (Y n).Finite ∧ (Y n).ncard ≤ N :=
    Filter.Eventually.of_forall fun n ↦ by
      have hspec := Classical.choose_spec (hcov_n n)
      refine ⟨hspec.1, ?_⟩
      exact_mod_cast (hspec.2.1.trans (Nat.le_ceil _))
  obtain ⟨hYfin, -⟩ := finite_ultraSet_of_ncard_le N hYbd
  have hcov_star : (ultraSet seq.A) ^ m ⊆ ultraSet Y * ultraSet (seq.S i) := by
    rw [← ultraSet_pow, ← ultraSet_mul]
    exact ultraSet_subset_of_eventually (Filter.Eventually.of_forall fun n ↦
      (Classical.choose_spec (hcov_n n)).2.2)
  have hYinter_fin : (ultraSet Y ∩ (seq.boundedSubgroup : Set _)).Finite :=
    hYfin.subset Set.inter_subset_left
  let FY : Finset seq.boundedSubgroup :=
    (hYinter_fin.preimage Subtype.val_injective.injOn).toFinset
  refine ⟨FY, ?_⟩
  intro g hg
  rcases Set.mem_mul.mp (hcov_star hg) with ⟨y, hy, s, hs, rfl⟩
  have hs_bd : s ∈ seq.boundedSubgroup := seq.mem_boundedSubgroup_of_mem_ultraSet_S hs
  have hy_bd : y ∈ seq.boundedSubgroup := by
    have hys : y * s ∈ seq.boundedSubgroup := (seq.mem_boundedSubgroup_iff).mpr ⟨m, hg⟩
    have hyEq : y = (y * s) * s⁻¹ := by group
    rw [hyEq]
    exact seq.boundedSubgroup.mul_mem hys (seq.boundedSubgroup.inv_mem hs_bd)
  refine Set.mem_iUnion₂.mpr ⟨⟨y, hy_bd⟩, ?_, s, hs, rfl⟩
  rw [Set.Finite.mem_toFinset]
  exact ⟨hy, hy_bd⟩

/-- **Compactness of projected bounded internal sets**: if `E n ⊆ A n ^ m` a.e., then
`π(E* ∩ G̃)` is compact in `seq.Model`. -/
theorem isCompact_proj_ultraSet {E : ∀ n, Set (seq.G n)} {m : ℕ}
    (hEm : ∀ᶠ n in (ultraFilter : Filter ℕ), E n ⊆ seq.A n ^ m) :
    IsCompact (seq.proj '' seq.boundedSet E) := by
  classical
  let _ : UniformSpace seq.Model := IsTopologicalGroup.rightUniformSpace seq.Model
  have hcg : (uniformity seq.Model).IsCountablyGenerated := by
    change (Filter.comap (fun p : seq.Model × seq.Model ↦ p.2 * p.1⁻¹)
      (nhds 1)).IsCountablyGenerated
    infer_instance
  refine IsSeqCompact.isCompact ?_
  intro y hy
  have hcov : ∀ i : ℕ, ∃ F : Finset seq.boundedSubgroup,
      seq.proj '' seq.boundedSet E ⊆ ⋃ z ∈ F, (seq.proj z) • seq.nbhd (i + 1) := fun i ↦ by
    obtain ⟨F, hF⟩ := seq.exists_finset_cover_pow m (i + 1)
    refine ⟨F, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    have hgAm : g.val ∈ (ultraSet seq.A) ^ m := by
      rw [← ultraSet_pow]; exact ultraSet_subset_of_eventually hEm hg
    rcases Set.mem_iUnion₂.mp (hF hgAm) with ⟨z, hz, s, hs, hEq⟩
    have hs_bd : s ∈ seq.boundedSubgroup := seq.mem_boundedSubgroup_of_mem_ultraSet_S hs
    refine Set.mem_iUnion₂.mpr ⟨z, hz, seq.proj ⟨s, hs_bd⟩, ⟨⟨s, hs_bd⟩, hs, rfl⟩, ?_⟩
    have hgEq : g = z * ⟨s, hs_bd⟩ := Subtype.ext hEq.symm
    rw [hgEq, map_mul]
    rfl
  -- Recursive extraction of nested infinite index sets and translates z_i
  have hstep : ∀ (i : ℕ) (I : Set ℕ), I.Infinite →
      ∃ z : seq.boundedSubgroup, (I ∩ {k | y k ∈ (seq.proj z) • seq.nbhd (i + 1)}).Infinite := by
    intro i I hI
    obtain ⟨F, hF⟩ := hcov i
    have hunion : I ⊆ ⋃ z ∈ F, (I ∩ {k | y k ∈ (seq.proj z) • seq.nbhd (i + 1)}) := by
      intro k hk
      rcases Set.mem_iUnion₂.mp (hF (hy k)) with ⟨z, hz, hzk⟩
      exact Set.mem_iUnion₂.mpr ⟨z, hz, hk, hzk⟩
    by_contra hall
    push Not at hall
    have hfin_u : (⋃ z ∈ F, (I ∩ {k | y k ∈ (seq.proj z) • seq.nbhd (i + 1)})).Finite :=
      F.finite_toSet.biUnion fun z _ ↦ hall z
    exact hI (hfin_u.subset hunion)
  let recPair : ℕ → {p : Set ℕ × seq.boundedSubgroup // p.1.Infinite} :=
    Nat.rec ⟨(Set.univ, 1), Set.infinite_univ⟩ fun i prev ↦
      let h := hstep i prev.val.1 prev.property
      let z := Classical.choose h
      ⟨(prev.val.1 ∩ {k | y k ∈ (seq.proj z) • seq.nbhd (i + 1)}, z), Classical.choose_spec h⟩
  let Iseq : ℕ → Set ℕ := fun i ↦ (recPair i).val.1
  let zseq : ℕ → seq.boundedSubgroup := fun i ↦ (recPair (i + 1)).val.2
  have hI_anti : ∀ {a b}, a ≤ b → Iseq b ⊆ Iseq a := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact Set.inter_subset_left.trans ih
  have hI_mem : ∀ i k, k ∈ Iseq (i + 1) → y k ∈ (seq.proj (zseq i)) • seq.nbhd (i + 1) :=
    fun i _ hk ↦ hk.2
  -- Extract strictly increasing subsequence φ with φ k ∈ Iseq (k + 1)
  have hnext : ∀ (k prev : ℕ), ∃ m : ℕ, prev < m ∧ m ∈ Iseq (k + 1) := fun k prev ↦ by
    have hinf := (recPair (k + 1)).property
    obtain ⟨m, hm, hgt⟩ := hinf.exists_gt prev
    exact ⟨m, hgt, hm⟩
  let φ : ℕ → ℕ :=
    Nat.rec ((recPair 1).property.nonempty.choose) fun k prev ↦ Classical.choose (hnext (k +
        1) prev)
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ (Classical.choose_spec (hnext (k + 1) (φ k))).1
  have hφ_mem : ∀ k, φ k ∈ Iseq (k + 1) := by
    intro k
    cases k with
    | zero => exact (recPair 1).property.nonempty.choose_spec
    | succ k => exact (Classical.choose_spec (hnext (k + 1) (φ k))).2
  -- Lift y (φ k) to x k ∈ boundedSet E
  let x : ℕ → seq.boundedSubgroup := fun k ↦ Classical.choose (hy (φ k))
  have hxE : ∀ k, (x k).val ∈ ultraSet E := fun k ↦ (Classical.choose_spec (hy (φ k))).1
  have hxproj : ∀ k, seq.proj (x k) = y (φ k) := fun k ↦ (Classical.choose_spec (hy (φ k))).2
  -- Choose sequence representatives for zseq i
  let zrep : ℕ → ∀ n, seq.G n := fun i ↦ Classical.choose (UltraGroup.mk_surjective (zseq i).val)
  have hzrep : ∀ i, UltraGroup.mk (zrep i) = (zseq i).val :=
    fun i ↦ Classical.choose_spec (UltraGroup.mk_surjective (zseq i).val)
  have hx_in_trans : ∀ i k, i ≤ k →
      (x k).val ∈ (zseq i).val • (ultraSet (seq.S (i + 1))) ^ 2 := by
    intro i k hik
    have hyk : seq.proj (x k) ∈ (seq.proj (zseq i)) • seq.nbhd (i + 1) := by
      rw [hxproj k]
      exact hI_mem i (φ k) (hI_anti (Nat.add_le_add_right hik 1) (hφ_mem k))
    rcases hyk with ⟨_, ⟨s, hs, rfl⟩, hEq⟩
    have hker : (zseq i * s)⁻¹ * x k ∈ seq.kernelSubgroup := by
      rw [← seq.proj_eq_one_iff, map_mul, map_inv, map_mul]
      have hEq' : seq.proj (zseq i) * seq.proj s = seq.proj (x k) := hEq
      rw [hEq', inv_mul_cancel]
    have hprod : (x k).val = (zseq i).val * (s.val * ((zseq i * s)⁻¹ * x k).val) := by
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
      group
    refine ⟨s.val * ((zseq i * s)⁻¹ * x k).val, ?_, hprod.symm⟩
    rw [sq]
    exact Set.mul_mem_mul hs (hker (i + 1))
  -- Apply countable saturation to B i n = E n ∩ (zrep i n • (S (i + 1) n) ^ 2)
  let B : ℕ → ∀ n, Set (seq.G n) := fun i n ↦ E n ∩ (zrep i n • (seq.S (i + 1) n) ^ 2)
  have hB_ultra : ∀ i, ultraSet (B i) =
      ultraSet E ∩ ((zseq i).val • (ultraSet (seq.S (i + 1))) ^ 2) := fun i ↦ by
    rw [ultraSet_inter, ultraSet_smul, ultraSet_pow, hzrep i]
  have hfip : ∀ M : ℕ, (⋂ i ≤ M, ultraSet (B i)).Nonempty := fun M ↦ by
    refine ⟨(x M).val, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
    rw [hB_ultra i]
    exact ⟨hxE M, hx_in_trans i M hi⟩
  obtain ⟨gLimVal, hgLim⟩ := iInter_ultraSet_nonempty B hfip
  have hgLimE : gLimVal ∈ ultraSet E := by
    have h0 := Set.mem_iInter.mp hgLim 0
    rw [hB_ultra 0] at h0
    exact h0.1
  have hgLim_bd : gLimVal ∈ seq.boundedSubgroup := by
    refine (seq.mem_boundedSubgroup_iff).mpr ⟨m, ?_⟩
    rw [← ultraSet_pow]
    exact ultraSet_subset_of_eventually hEm hgLimE
  let gLim : seq.boundedSubgroup := ⟨gLimVal, hgLim_bd⟩
  refine ⟨seq.proj gLim, ⟨gLim, hgLimE, rfl⟩, φ, hφ_strict, ?_⟩
  rw [(seq.nhds_hasBasis_nbhd (seq.proj gLim)).tendsto_right_iff]
  intro i _
  refine Filter.eventually_atTop.mpr ⟨i, fun k hk ↦ ?_⟩
  have h1 : gLim.val ∈ (zseq i).val • (ultraSet (seq.S (i + 1))) ^ 2 := by
    have hi := Set.mem_iInter.mp hgLim i
    rw [hB_ultra i] at hi
    exact hi.2
  have h2 : (x k).val ∈ (zseq i).val • (ultraSet (seq.S (i + 1))) ^ 2 := hx_in_trans i k hk
  rcases h1 with ⟨u, hu, hgu⟩
  rcases h2 with ⟨v, hv, hxv⟩
  have hdiff : (gLim⁻¹ * x k).val ∈ ultraSet (seq.S i) := by
    have hEq : (gLim⁻¹ * x k).val = u⁻¹ * v := by
      have hgu' : (zseq i).val * u = gLim.val := hgu
      have hxv' : (zseq i).val * v = (x k).val := hxv
      change gLim.val⁻¹ * (x k).val = u⁻¹ * v
      rw [← hgu', ← hxv']; group
    rw [hEq]
    have huinv : u⁻¹ ∈ (ultraSet (seq.S (i + 1))) ^ 2 := by
      have hinv2 : ((ultraSet (seq.S (i + 1))) ^ 2)⁻¹ = (ultraSet (seq.S (i + 1))) ^ 2 := by
        rw [← inv_pow, seq.ultraSet_S_inv]
      rwa [← hinv2, Set.inv_mem_inv]
    have h4 : u⁻¹ * v ∈ (ultraSet (seq.S (i + 1))) ^ 4 := by
      have hmul := Set.mul_mem_mul huinv hv
      simpa [← pow_add] using hmul
    exact seq.ultraSet_S_pow_four_subset i h4
  refine ⟨seq.proj (gLim⁻¹ * x k), ⟨gLim⁻¹ * x k, hdiff, rfl⟩, ?_⟩
  change seq.proj gLim * seq.proj (gLim⁻¹ * x k) = y (φ k)
  rw [← map_mul, mul_inv_cancel_left, hxproj k]

theorem isCompact_nbhd (i : ℕ) : IsCompact (seq.nbhd i) :=
  seq.isCompact_proj_ultraSet (m := 4)
    (Filter.Eventually.of_forall fun n ↦ (seq.hSprops i n).2.2.2)

/-- `seq.Model` is locally compact (`LocallyCompactSpace`). -/
instance instLocallyCompactSpaceModel : LocallyCompactSpace seq.Model :=
  LocallyCompactSpace.of_hasBasis (fun x ↦ seq.nhds_hasBasis_nbhd x)
    fun x i _ ↦ (seq.isCompact_nbhd i).image (continuous_const_mul x)

/-- **Internal sandwiching**: for any compact `C ⊆ V` open in `seq.Model`, there is a bounded
internal set `B` with `C ⊆ π(B*)` and `B* ⊆ π⁻¹(V)`. -/
theorem exists_internal_sandwich {C V : Set seq.Model} (hC : IsCompact C) (hV : IsOpen V)
    (hCV : C ⊆ V) :
    ∃ B : ∀ n, Set (seq.G n),
      (∃ m : ℕ, ∀ᶠ n in (ultraFilter : Filter ℕ), B n ⊆ seq.A n ^ m) ∧
      C ⊆ seq.proj '' seq.boundedSet B ∧
      seq.boundedSet B ⊆ seq.proj ⁻¹' V := by
  classical
  have hpt : ∀ x ∈ C, ∃ i : ℕ, x • seq.nbhd i ⊆ V := fun x hx ↦ by
    have hmem : V ∈ nhds x := hV.mem_nhds (hCV hx)
    rcases (seq.nhds_hasBasis_nbhd x).mem_iff.mp hmem with ⟨i, -, hi⟩
    exact ⟨i, hi⟩
  let idx : seq.Model → ℕ := fun x ↦ if hx : x ∈ C then Classical.choose (hpt x hx) else 0
  have hcov_open : C ⊆ ⋃ x ∈ C, interior (x • seq.nbhd (idx x)) := fun x hx ↦ by
    refine Set.mem_iUnion₂.mpr ⟨x, hx, ?_⟩
    have hmem : x • seq.nbhd (idx x) ∈ nhds x :=
      (seq.nhds_hasBasis_nbhd x).mem_of_mem trivial
    exact mem_interior_iff_mem_nhds.mpr hmem
  obtain ⟨F, hFC, hFfin, hFcov⟩ := hC.elim_finite_subcover_image
    (fun x _ ↦ isOpen_interior) hcov_open
  let Ff : Finset seq.Model := hFfin.toFinset
  have hFf_mem : ∀ {x : seq.Model}, x ∈ Ff ↔ x ∈ F := fun {_} ↦ hFfin.mem_toFinset
  let liftF : seq.Model → seq.boundedSubgroup :=
    fun x ↦ Classical.choose (seq.proj_surjective x)
  have hliftF : ∀ x, seq.proj (liftF x) = x :=
    fun x ↦ Classical.choose_spec (seq.proj_surjective x)
  let repF : seq.Model → ∀ n, seq.G n :=
    fun x ↦ Classical.choose (UltraGroup.mk_surjective (liftF x).val)
  have hrepF : ∀ x, UltraGroup.mk (repF x) = (liftF x).val :=
    fun x ↦ Classical.choose_spec (UltraGroup.mk_surjective (liftF x).val)
  let B : ∀ n, Set (seq.G n) := fun n ↦ ⋃ x ∈ Ff, repF x n • seq.S (idx x) n
  have hB_ultra : ultraSet B = ⋃ x ∈ Ff, (liftF x).val • ultraSet (seq.S (idx x)) := by
    have h1 : B = fun n ↦ ⋃ x ∈ Ff, repF x n • seq.S (idx x) n := rfl
    rw [h1, ultraSet_iUnion_finset]
    refine Set.iUnion₂_congr fun x _ ↦ ?_
    rw [ultraSet_smul, hrepF x]
  have hB_bd : ∃ m : ℕ, ∀ᶠ n in (ultraFilter : Filter ℕ), B n ⊆ seq.A n ^ m := by
    have hmlift : ∀ x : seq.Model, ∃ m : ℕ, (liftF x).val ∈ (ultraSet seq.A) ^ m :=
      fun x ↦ (seq.mem_boundedSubgroup_iff).mp (liftF x).property
    let mF : ℕ := Ff.sup (fun x ↦ Classical.choose (hmlift x)) + 4
    refine ⟨mF, ?_⟩
    rw [← ultraSet_subset_iff, ultraSet_pow, hB_ultra]
    refine Set.iUnion₂_subset fun x hx ↦ ?_
    have hx_pow : (liftF x).val ∈ (ultraSet seq.A) ^ (Classical.choose (hmlift x)) :=
      Classical.choose_spec (hmlift x)
    have hS4 : ultraSet (seq.S (idx x)) ⊆ (ultraSet seq.A) ^ 4 := by
      rw [← ultraSet_pow]
      exact ultraSet_subset_of_eventually (Filter.Eventually.of_forall fun n ↦
        (seq.hSprops (idx x) n).2.2.2)
    have h1 : (liftF x).val • ultraSet (seq.S (idx x)) ⊆
        (ultraSet seq.A) ^ (Classical.choose (hmlift x) + 4) := by
      rintro _ ⟨s, hs, rfl⟩
      rw [pow_add]
      exact Set.mul_mem_mul hx_pow (hS4 hs)
    have h1A : (1 : UltraGroup seq.G) ∈ ultraSet seq.A :=
      Filter.Eventually.of_forall fun n ↦ (seq.hA n).one_mem
    have hle : Classical.choose (hmlift x) + 4 ≤ mF :=
      Nat.add_le_add_right (Finset.le_sup (f := fun x ↦ Classical.choose (hmlift x)) hx) 4
    exact h1.trans (Set.pow_subset_pow_right h1A hle)
  refine ⟨B, hB_bd, ?_, ?_⟩
  · intro y hy
    rcases Set.mem_iUnion₂.mp (hFcov hy) with ⟨x, hxF, hyx⟩
    have hyx' : y ∈ x • seq.nbhd (idx x) := interior_subset hyx
    rcases hyx' with ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨liftF x * s, ?_, ?_⟩
    · change (liftF x).val * s.val ∈ ultraSet B
      rw [hB_ultra]
      exact Set.mem_iUnion₂.mpr ⟨x, hFf_mem.mpr hxF, s.val, hs, rfl⟩
    · rw [map_mul, hliftF x]; rfl
  · intro g hg
    change g.val ∈ ultraSet B at hg
    rw [hB_ultra] at hg
    rcases Set.mem_iUnion₂.mp hg with ⟨x, hxFf, s, hs, hEq⟩
    have hs_bd : s ∈ seq.boundedSubgroup := seq.mem_boundedSubgroup_of_mem_ultraSet_S hs
    have hgEq : g = liftF x * ⟨s, hs_bd⟩ := Subtype.ext hEq.symm
    change seq.proj g ∈ V
    rw [hgEq, map_mul, hliftF x]
    have hxC : x ∈ C := hFC (hFf_mem.mp hxFf)
    have hsub : x • seq.nbhd (idx x) ⊆ V := by
      simp only [idx, dite_eq_left hxC]
      exact Classical.choose_spec (hpt x hxC)
    exact hsub ⟨seq.proj ⟨s, hs_bd⟩, ⟨⟨s, hs_bd⟩, hs, rfl⟩, rfl⟩

/-- **Exact internal pullback of a compact open subgroup**: any compact open subgroup
`H ≤ seq.Model` contained in `nbhd 1` pulls back to an exact internal subgroup `B* = π⁻¹(H)`
such that for `ultraFilter`-a.e. `n`, `B n` is a finite subgroup of `G n` contained in `A n ^ 4`. -/
theorem exists_internal_subgroup_of_compact_openSubgroup (H : OpenSubgroup seq.Model)
    (hHc : IsCompact (H : Set seq.Model)) (hHsub : (H : Set seq.Model) ⊆ seq.nbhd 1) :
    ∃ B : ∀ n, Set (seq.G n),
      ({g : seq.boundedSubgroup | seq.proj g ∈ H} = seq.boundedSet B) ∧
      (∀ᶠ n in (ultraFilter : Filter ℕ),
        (B n).Finite ∧ (1 : seq.G n) ∈ B n ∧ (B n)⁻¹ = B n ∧ B n * B n = B n ∧
        B n ⊆ seq.A n ^ 4) := by
  obtain ⟨B, ⟨m, hm⟩, hC, hV⟩ := seq.exists_internal_sandwich hHc H.isOpen Subset.rfl
  rcases (seq.nhds_one_hasBasis_nbhd).mem_iff.mp (H.isOpen.mem_nhds H.one_mem) with ⟨i, -, hi⟩
  let B' : ∀ n, Set (seq.G n) := fun n ↦ B n * seq.S i n
  have hB'_sub_A4 : ultraSet B' ⊆ ultraSet (fun n ↦ seq.A n ^ 4) := by
    intro g hg
    have hgb : g ∈ seq.boundedSubgroup := by
      rw [ultraSet_mul] at hg
      rcases Set.mem_mul.mp hg with ⟨b, hb, s, hs, rfl⟩
      have hb_bd : b ∈ seq.boundedSubgroup := by
        refine (seq.mem_boundedSubgroup_iff).mpr ⟨m, ?_⟩
        rw [← ultraSet_pow]; exact ultraSet_subset_of_eventually hm hb
      exact seq.boundedSubgroup.mul_mem hb_bd (seq.mem_boundedSubgroup_of_mem_ultraSet_S hs)
    have hproj_H : seq.proj ⟨g, hgb⟩ ∈ H := by
      rw [ultraSet_mul] at hg
      rcases Set.mem_mul.mp hg with ⟨b, hb, s, hs, hEq⟩
      have hb_bd : b ∈ seq.boundedSubgroup := by
        refine (seq.mem_boundedSubgroup_iff).mpr ⟨m, ?_⟩
        rw [← ultraSet_pow]; exact ultraSet_subset_of_eventually hm hb
      have hs_bd : s ∈ seq.boundedSubgroup := seq.mem_boundedSubgroup_of_mem_ultraSet_S hs
      have hgEq : (⟨g, hgb⟩ : seq.boundedSubgroup) = ⟨b, hb_bd⟩ * ⟨s, hs_bd⟩ := Subtype.ext hEq.symm
      rw [hgEq, map_mul]
      exact H.mul_mem (hV hb) (hi ⟨⟨s, hs_bd⟩, hs, rfl⟩)
    have hnb1 : seq.proj ⟨g, hgb⟩ ∈ seq.nbhd 1 := hHsub hproj_H
    rcases hnb1 with ⟨s, hs, hEq⟩
    have hker : s⁻¹ * ⟨g, hgb⟩ ∈ seq.kernelSubgroup := by
      rw [← seq.proj_eq_one_iff, map_mul, map_inv, hEq, inv_mul_cancel]
    have hgEq : g = s.val * (s⁻¹ * ⟨g, hgb⟩).val := by
      change g = s.val * (s.val⁻¹ * g); group
    rw [hgEq]
    have hS0 : s.val * (s⁻¹ * ⟨g, hgb⟩).val ∈ ultraSet (seq.S 0) :=
      seq.ultraSet_S_sq_subset 0 (by rw [sq]; exact Set.mul_mem_mul hs (hker 1))
    have hS0_eq : ultraSet (seq.S 0) = ultraSet (fun n ↦ seq.A n ^ 4) := by
      congr 1; funext n; exact seq.hS0 n
    rwa [← hS0_eq]
  have hpre_eq : {g : seq.boundedSubgroup | seq.proj g ∈ H} = seq.boundedSet B' := by
    ext g
    simp only [Set.mem_ofPred_eq, boundedSet]
    constructor
    · intro hgH
      rcases hC hgH with ⟨b, hb, hEq⟩
      have hker : b⁻¹ * g ∈ seq.kernelSubgroup := by
        rw [← seq.proj_eq_one_iff, map_mul, map_inv, hEq, inv_mul_cancel]
      have hgEq : g.val = b.val * (b⁻¹ * g).val := by
        change g.val = b.val * (b.val⁻¹ * g.val); group
      rw [hgEq, ultraSet_mul]
      exact Set.mul_mem_mul hb (hker i)
    · intro hgB'
      rw [ultraSet_mul] at hgB'
      rcases Set.mem_mul.mp hgB' with ⟨b, hb, s, hs, hEq⟩
      have hb_bd : b ∈ seq.boundedSubgroup := by
        refine (seq.mem_boundedSubgroup_iff).mpr ⟨m, ?_⟩
        rw [← ultraSet_pow]; exact ultraSet_subset_of_eventually hm hb
      have hs_bd : s ∈ seq.boundedSubgroup := seq.mem_boundedSubgroup_of_mem_ultraSet_S hs
      have hgEq : g = ⟨b, hb_bd⟩ * ⟨s, hs_bd⟩ := Subtype.ext hEq.symm
      rw [hgEq, map_mul]
      exact H.mul_mem (hV hb) (hi ⟨⟨s, hs_bd⟩, hs, rfl⟩)
  have hiff : ∀ g : seq.boundedSubgroup, seq.proj g ∈ H ↔ g.val ∈ ultraSet B' := fun g ↦ by
    simpa [boundedSet] using Set.ext_iff.mp hpre_eq g
  have hB'_sub_bd : ∀ {u : UltraGroup seq.G}, u ∈ ultraSet B' → u ∈ seq.boundedSubgroup :=
    fun hu ↦ (seq.mem_boundedSubgroup_iff).mpr ⟨4, by rw [← ultraSet_pow]; exact hB'_sub_A4 hu⟩
  have h1_star : (1 : UltraGroup seq.G) ∈ ultraSet B' :=
    (hiff 1).mp (by rw [map_one]; exact H.one_mem)
  have hinv_star : (ultraSet B')⁻¹ = ultraSet B' := by
    ext u
    simp only [Set.mem_inv]
    constructor
    · intro hu
      have hub : u⁻¹ ∈ seq.boundedSubgroup := hB'_sub_bd hu
      have huH : seq.proj ⟨u⁻¹, hub⟩ ∈ H := (hiff ⟨u⁻¹, hub⟩).mpr hu
      have hinvB : (⟨u⁻¹, hub⟩⁻¹ : seq.boundedSubgroup).val ∈ ultraSet B' :=
        (hiff _).mp (by rw [map_inv]; exact H.inv_mem huH)
      simpa using hinvB
    · intro hu
      have hub : u ∈ seq.boundedSubgroup := hB'_sub_bd hu
      have huH : seq.proj ⟨u, hub⟩ ∈ H := (hiff ⟨u, hub⟩).mpr hu
      have hinvB : (⟨u, hub⟩⁻¹ : seq.boundedSubgroup).val ∈ ultraSet B' :=
        (hiff _).mp (by rw [map_inv]; exact H.inv_mem huH)
      exact hinvB
  have hmul_star : ultraSet B' * ultraSet B' = ultraSet B' := by
    ext u
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      have hab : a ∈ seq.boundedSubgroup := hB'_sub_bd ha
      have hbb : b ∈ seq.boundedSubgroup := hB'_sub_bd hb
      have haH : seq.proj ⟨a, hab⟩ ∈ H := (hiff ⟨a, hab⟩).mpr ha
      have hbH : seq.proj ⟨b, hbb⟩ ∈ H := (hiff ⟨b, hbb⟩).mpr hb
      exact (hiff (⟨a, hab⟩ * ⟨b, hbb⟩)).mp (by rw [map_mul]; exact H.mul_mem haH hbH)
    · intro hu
      exact ⟨u, hu, 1, h1_star, mul_one u⟩
  have hsubA4_ae : ∀ᶠ n in (ultraFilter : Filter ℕ), B' n ⊆ seq.A n ^ 4 :=
    ultraSet_subset_iff.mp hB'_sub_A4
  have h1_ae : ∀ᶠ n in (ultraFilter : Filter ℕ), (1 : seq.G n) ∈ B' n := h1_star
  have hinv_ae : ∀ᶠ n in (ultraFilter : Filter ℕ), (B' n)⁻¹ = B' n := by
    have h1 : ∀ᶠ n in (ultraFilter : Filter ℕ), (B' n)⁻¹ ⊆ B' n :=
      ultraSet_subset_iff.mp (by rw [ultraSet_inv, hinv_star])
    have h2 : ∀ᶠ n in (ultraFilter : Filter ℕ), B' n ⊆ (B' n)⁻¹ :=
      ultraSet_subset_iff.mp (by rw [ultraSet_inv, hinv_star])
    exact (h1.and h2).mono fun _ ⟨a, b⟩ ↦ Set.Subset.antisymm a b
  have hmul_ae : ∀ᶠ n in (ultraFilter : Filter ℕ), B' n * B' n = B' n := by
    have h1 : ∀ᶠ n in (ultraFilter : Filter ℕ), B' n * B' n ⊆ B' n :=
      ultraSet_subset_iff.mp (by rw [ultraSet_mul (B := B') (C := B'), hmul_star])
    have h2 : ∀ᶠ n in (ultraFilter : Filter ℕ), B' n ⊆ B' n * B' n :=
      ultraSet_subset_iff.mp (by rw [ultraSet_mul (B := B') (C := B'), hmul_star])
    exact (h1.and h2).mono fun _ ⟨a, b⟩ ↦ Set.Subset.antisymm a b
  refine ⟨B', hpre_eq, (hsubA4_ae.and (h1_ae.and (hinv_ae.and hmul_ae))).mono fun n hn ↦ ?_⟩
  rcases hn with ⟨hsub, h1n, hinvn, hmuln⟩
  have hA4fin : (seq.A n ^ 4).Finite := by
    rw [← cayleyBall_def]; exact finite_cayleyBall (seq.hAfin n) 4
  exact ⟨hA4fin.subset hsub, h1n, hinvn, hmuln, hsub⟩

/-- Finite left-translate covering of `π(A*)` by any open neighborhood of `1` in `seq.Model`, with
translates taken inside `A*`. -/
theorem exists_finset_cover_ultraSet_A {V : Set seq.Model} (hV : V ∈ nhds (1 : seq.Model)) :
    ∃ X : Finset seq.boundedSubgroup,
      (∀ x ∈ X, x.val ∈ ultraSet seq.A) ∧
      seq.proj '' seq.boundedSet seq.A ⊆ ⋃ x ∈ X, (seq.proj x) • V := by
  classical
  rcases (seq.nhds_one_hasBasis_nbhd).mem_iff.mp hV with ⟨i, -, hi⟩
  let Xn : ∀ n, Set (seq.G n) := fun n ↦ Classical.choose (seq.hScov i n)
  let N : ℕ := Nat.ceil (seq.M i)
  have hXbd : ∀ᶠ n in (ultraFilter : Filter ℕ), (Xn n).Finite ∧ (Xn n).ncard ≤ N :=
    Filter.Eventually.of_forall fun n ↦ by
      have hspec := Classical.choose_spec (seq.hScov i n)
      refine ⟨hspec.1, ?_⟩
      exact_mod_cast (hspec.2.2.1.trans (Nat.le_ceil _))
  obtain ⟨hXfin, -⟩ := finite_ultraSet_of_ncard_le N hXbd
  have hXA : ultraSet Xn ⊆ ultraSet seq.A :=
    ultraSet_subset_of_eventually (Filter.Eventually.of_forall fun n ↦
      (Classical.choose_spec (seq.hScov i n)).2.1)
  have hAcov : ultraSet seq.A ⊆ ultraSet Xn * ultraSet (seq.S i) := by
    rw [← ultraSet_mul]
    exact ultraSet_subset_of_eventually (Filter.Eventually.of_forall fun n ↦
      (Classical.choose_spec (seq.hScov i n)).2.2.2)
  have hXsub_bd : ∀ {u : UltraGroup seq.G}, u ∈ ultraSet Xn → u ∈ seq.boundedSubgroup :=
    fun hu ↦ (seq.mem_boundedSubgroup_iff).mpr ⟨1, by simpa using hXA hu⟩
  have hXpre : (Subtype.val ⁻¹' ultraSet Xn : Set seq.boundedSubgroup).Finite :=
    hXfin.preimage Subtype.val_injective.injOn
  let FX : Finset seq.boundedSubgroup := hXpre.toFinset
  refine ⟨FX, fun x hx ↦ hXA (hXpre.mem_toFinset.mp hx), ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  rcases Set.mem_mul.mp (hAcov ha) with ⟨x, hx, s, hs, hEq⟩
  have hx_bd : x ∈ seq.boundedSubgroup := hXsub_bd hx
  have hs_bd : s ∈ seq.boundedSubgroup := seq.mem_boundedSubgroup_of_mem_ultraSet_S hs
  have haEq : a = ⟨x, hx_bd⟩ * ⟨s, hs_bd⟩ := Subtype.ext hEq.symm
  refine Set.mem_iUnion₂.mpr ⟨⟨x, hx_bd⟩, hXpre.mem_toFinset.mpr hx,
    seq.proj ⟨s, hs_bd⟩, hi ⟨⟨s, hs_bd⟩, hs, rfl⟩, ?_⟩
  rw [haEq, map_mul]
  rfl

end ApproxSeq
end ApproxSeqModel
end Group
