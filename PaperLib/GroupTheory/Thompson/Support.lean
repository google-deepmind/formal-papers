module

public import PaperLib.GroupTheory.Thompson.PrefixSubst
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Clopen Support and Finite-Order Tree Permutations of $V$

This module develops the topological support theory and finite-order classification for Richard
Thompson's group $V$ (`ThompsonGroupV`) acting on Cantor space `ℕ → Bool`:

1. **Moved-point set versus clopen topological support** (`ThompsonGroupV.movedSet`,
   `ThompsonGroupV.clopenSupport`, `ThompsonGroupV.HasSmallSupport`,
   `ThompsonGroupV.HasSmallClopenSupport`, `ThompsonGroupV.dyadicShiftF`): open moved-point sets,
   cone-wise fixed-point analysis via periodic tails, exact union-of-cones formula and clopenness
   of topological support, cone-fixing characterization of small clopen support, and the standard
   dyadic shift witness in $F$ whose moved-point set is open and dense but not closed.
2. **Symmetric tree permutations and finite-order elements** (`ThompsonGroupV.treePerm`,
   `ThompsonGroupV.isOfFinOrder_iff_exists_treePerm`): the injective monoid homomorphism
   `Equiv.Perm (Fin D.numLeaves) →* ThompsonGroupV`, equality of open and clopen supports on tree
   permutations, characterization of finite-order elements of $V$ as symmetric tree permutations
   via iterated least common refinements of image partitions, and torsion-freeness of $F$.

## Main declarations

- `ThompsonGroupV.movedSet`, `ThompsonGroupV.isOpen_movedSet`, `ThompsonGroupV.clopenSupport`,
  `ThompsonGroupV.clopenSupport_mkTreePair`, `ThompsonGroupV.isClopen_clopenSupport`,
  `ThompsonGroupV.HasSmallSupport`, `ThompsonGroupV.HasSmallClopenSupport`,
  `ThompsonGroupV.hasSmallClopenSupport_iff_exists_wordCylinder_fixed`,
  `ThompsonGroupV.dyadicShiftF`, `ThompsonGroupV.movedSet_dyadicShiftF`,
  `ThompsonGroupV.not_isClosed_movedSet_dyadicShiftF`,
  `ThompsonGroupV.clopenSupport_dyadicShiftF`.
- `ThompsonGroupV.treePerm`, `ThompsonGroupV.treePerm_injective`,
  `ThompsonGroupV.movedSet_treePerm`, `ThompsonGroupV.movedSet_treePerm_eq_clopenSupport`,
  `ThompsonGroupV.isOfFinOrder_iff_exists_treePerm`,
  `ThompsonGroupV.movedSet_eq_clopenSupport_of_isOfFinOrder`,
  `ThompsonGroupV.isClopen_movedSet_of_isOfFinOrder`,
  `ThompsonGroupV.eq_one_of_mem_thompsonF_of_isOfFinOrder`.

## References

* James Belk, Collin Bleak, Martyn Quick, Rachel Skipper, *The Maximality of $T$ in Thompson's
  group $V$*, arXiv:2409.12621 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set Function Topology
open scoped BinaryTree Finset Pointwise

namespace ThompsonGroupV

/-! ### 1. Moved-point set, periodic fixed points, and clopen topological support -/

/-- Extensionality of elements of `ThompsonGroupV` via their Cantor-space action. -/
theorem ext_smul {g h : ThompsonGroupV} (H : ∀ x : ℕ → Bool, g • x = h • x) : g = h :=
  Subtype.ext (Homeomorph.ext H)

/-- The open support (moved-point set) `{x | g • x ≠ x}` of `g : ThompsonGroupV` in `ℕ → Bool`. -/
def movedSet (g : ThompsonGroupV) : Set (ℕ → Bool) :=
  {x | g • x ≠ x}

/-- Definitional expansion of `ThompsonGroupV.movedSet`. -/
theorem movedSet_def (g : ThompsonGroupV) : movedSet g = {x | g • x ≠ x} := by rfl

@[simp, grind =] theorem mem_movedSet_iff {g : ThompsonGroupV} {x : ℕ → Bool} :
    x ∈ movedSet g ↔ g • x ≠ x := Iff.rfl

@[simp] theorem movedSet_one : movedSet 1 = ∅ := by
  ext x; simp

/-- `movedSet g` is empty if and only if `g = 1`. -/
@[simp] theorem movedSet_eq_empty_iff {g : ThompsonGroupV} : movedSet g = ∅ ↔ g = 1 := by
  refine ⟨fun h ↦ ext_smul fun x ↦ ?_, fun h ↦ h ▸ movedSet_one⟩
  have hx : x ∉ movedSet g := by simp [h]
  simpa using hx

@[simp] theorem movedSet_inv (g : ThompsonGroupV) : movedSet g⁻¹ = movedSet g := by
  ext x
  simp only [mem_movedSet_iff, ne_eq]
  rw [inv_smul_eq_iff, eq_comm]

/-- Subadditivity of `movedSet` under multiplication in `ThompsonGroupV`. -/
theorem movedSet_mul_subset (g h : ThompsonGroupV) :
    movedSet (g * h) ⊆ movedSet g ∪ movedSet h := by
  intro x hx
  by_contra hnot
  simp only [Set.mem_union, mem_movedSet_iff, not_or, not_not] at hnot
  exact hx (by rw [mul_smul, hnot.2, hnot.1])

/-- Conjugation equivariance of `movedSet`: `movedSet (g * h * g⁻¹) = g • movedSet h`. -/
theorem movedSet_conj (g h : ThompsonGroupV) : movedSet (g * h * g⁻¹) = g • movedSet h := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem, mem_movedSet_iff, mem_movedSet_iff]
  simp only [mul_smul]
  exact ⟨fun hne heq ↦ hne ((MulAction.injective g) (by simp only [heq, smul_inv_smul])),
    fun hne heq ↦ hne (by simpa [smul_inv_smul] using congrArg (g⁻¹ • ·) heq)⟩

/-- Every element `g : ThompsonGroupV` maps its own `movedSet g` into itself. -/
theorem smul_mem_movedSet_iff {g : ThompsonGroupV} {x : ℕ → Bool} :
    g • x ∈ movedSet g ↔ x ∈ movedSet g := by
  simp [(MulAction.injective g).ne_iff]

/-- Two elements of `ThompsonGroupV` with disjoint moved-point sets commute. -/
theorem commute_of_disjoint_movedSet {g h : ThompsonGroupV}
    (hd : Disjoint (movedSet g) (movedSet h)) : Commute g h := by
  apply ext_smul; intro x
  change g • (h • x) = h • (g • x)
  by_cases hxg : x ∈ movedSet g
  · have hxh : h • x = x := not_not.mp (Set.disjoint_left.mp hd hxg)
    have hgxh : h • (g • x) = g • x :=
      not_not.mp (Set.disjoint_left.mp hd (smul_mem_movedSet_iff.mpr hxg))
    rw [hxh, hgxh]
  · have hxg_eq : g • x = x := not_not.mp hxg
    by_cases hxh : x ∈ movedSet h
    · have hhxg : g • (h • x) = h • x :=
        not_not.mp (Set.disjoint_right.mp hd (smul_mem_movedSet_iff.mpr hxh))
      rw [hxg_eq, hhxg]
    · have hxh_eq : h • x = x := not_not.mp hxh
      rw [hxh_eq, hxg_eq, hxh_eq]

/-- The moved-point set `movedSet g` is open in Cantor space `ℕ → Bool`. -/
theorem isOpen_movedSet (g : ThompsonGroupV) : IsOpen (movedSet g) :=
  isOpen_ne_fun (g : (ℕ → Bool) ≃ₜ (ℕ → Bool)).continuous continuous_id

private def periodicSeq (γ : List Bool) (hγ : γ ≠ []) : ℕ → Bool :=
  fun n ↦ γ[n % γ.length]'(Nat.mod_lt n (List.length_pos_iff.mpr hγ))

private lemma prependWord_periodicSeq {γ : List Bool} (hγ : γ ≠ []) :
    PiNat.prependWord γ (periodicSeq γ hγ) = periodicSeq γ hγ := by
  ext n
  rcases lt_or_ge n γ.length with hn | hn
  · rw [PiNat.prependWord_apply_of_lt hn, periodicSeq]; simp [Nat.mod_eq_of_lt hn]
  · rw [PiNat.prependWord_apply_of_le hn, periodicSeq, periodicSeq]
    have heq : (n - γ.length) % γ.length = n % γ.length := by
      conv_rhs => rw [← Nat.sub_add_cancel hn, Nat.add_mod_right]
    simp [heq]

private lemma prependWord_eq_self_iff_periodicSeq {γ : List Bool} (hγ : γ ≠ []) {w : ℕ → Bool} :
    PiNat.prependWord γ w = w ↔ w = periodicSeq γ hγ := by
  refine ⟨fun hw ↦ funext fun n ↦ ?_, fun h ↦ h ▸ prependWord_periodicSeq hγ⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n γ.length with hn | hn
    · have := congrFun hw n
      rw [PiNat.prependWord_apply_of_lt hn] at this
      rw [← this, periodicSeq]; simp [Nat.mod_eq_of_lt hn]
    · have hpos : 0 < γ.length := List.length_pos_iff.mpr hγ
      have := congrFun hw n
      rw [PiNat.prependWord_apply_of_le hn] at this
      rw [← this, ih (n - γ.length) (by omega), periodicSeq, periodicSeq]
      have heq : (n - γ.length) % γ.length = n % γ.length := by
        conv_rhs => rw [← Nat.sub_add_cancel hn, Nat.add_mod_right]
      simp [heq]

private lemma closure_wordCylinder_diff_singleton (u : List Bool) (x₀ : ℕ → Bool) :
    closure (PiNat.wordCylinder u \ {x₀}) = PiNat.wordCylinder u := by
  refine Subset.antisymm
    ((closure_mono Set.sdiff_subset).trans (PiNat.isClosed_wordCylinder u).closure_eq.subset) ?_
  intro y hy
  rcases ne_or_eq y x₀ with hne | rfl
  · exact subset_closure ⟨hy, hne⟩
  · refine mem_closure_of_tendsto
      (f := fun N : ℕ ↦ PiNat.flipAt (u.length + N) y) (b := .atTop) ?_ ?_
    · rw [tendsto_pi_nhds]; intro k
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop k] with N hN
      rw [PiNat.coe_flipAt]
      exact (TauCeti.bitFlip_apply_of_ne (by omega) y).symm
    · refine Filter.Eventually.of_forall fun N ↦ ⟨?_, ?_⟩
      · rw [PiNat.mem_wordCylinder_iff] at hy ⊢
        intro j hj; rw [PiNat.coe_flipAt, TauCeti.bitFlip_apply_of_ne (by omega), hy j hj]
      · intro heq; have := congrFun heq (u.length + N); simp [PiNat.coe_flipAt] at this

private lemma closure_movedSet_inter_wordCylinder_leafAddr (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (i : Fin D.numLeaves) :
    closure (movedSet (mkTreePair D R σ) ∩ PiNat.wordCylinder (D.leafAddr i)) =
      if R.leafAddr (σ i) = D.leafAddr i then ∅ else PiNat.wordCylinder (D.leafAddr i) := by
  set u := D.leafAddr i
  set v := R.leafAddr (σ i)
  split_ifs with huv
  · suffices h : movedSet (mkTreePair D R σ) ∩ PiNat.wordCylinder u = ∅ by simp [h]
    ext x; simp only [Set.mem_inter_iff, mem_movedSet_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    rintro hmov hx
    rw [← PiNat.range_prependWord] at hx; obtain ⟨w, rfl⟩ := hx
    apply hmov; change mkTreePair D R σ • PiNat.prependWord (D.leafAddr i) w = _
    rw [mkTreePair_smul_prependWord]; exact congrArg (PiNat.prependWord · w) huv
  · by_cases hinc : PiNat.Incomparable u v
    · have hsub : PiNat.wordCylinder u ⊆ movedSet (mkTreePair D R σ) := by
        rintro x hx hfix
        rw [← PiNat.range_prependWord] at hx; obtain ⟨w, rfl⟩ := hx
        change mkTreePair D R σ • PiNat.prependWord (D.leafAddr i) w = _ at hfix
        rw [mkTreePair_smul_prependWord] at hfix
        exact Set.disjoint_left.mp (PiNat.disjoint_wordCylinder_iff_incomparable.mpr hinc)
          (PiNat.prependWord_mem_wordCylinder u w)
          (hfix ▸ PiNat.prependWord_mem_wordCylinder v w)
      rw [Set.inter_eq_self_of_subset_right hsub, (PiNat.isClosed_wordCylinder u).closure_eq]
    · rw [PiNat.incomparable_iff, not_and_or, not_not, not_not] at hinc
      rcases hinc with ⟨γ, hγ_eq⟩ | ⟨γ, hγ_eq⟩
      · have hγ : γ ≠ [] := fun h0 ↦ huv (by simp [h0] at hγ_eq; exact hγ_eq.symm)
        have hinter : movedSet (mkTreePair D R σ) ∩ PiNat.wordCylinder u =
            PiNat.wordCylinder u \ {PiNat.prependWord u (periodicSeq γ hγ)} := by
          ext x; constructor
          · rintro ⟨hx_mov, hx⟩
            rw [← PiNat.range_prependWord] at hx; obtain ⟨w, rfl⟩ := hx
            refine ⟨PiNat.prependWord_mem_wordCylinder u w, fun heq ↦ hx_mov ?_⟩
            obtain rfl := PiNat.prependWord_injective u heq
            change mkTreePair D R σ • PiNat.prependWord (D.leafAddr i) _ = _
            rw [mkTreePair_smul_prependWord]
            change PiNat.prependWord v _ = PiNat.prependWord u _
            rw [← hγ_eq, PiNat.prependWord_append, prependWord_periodicSeq]
          · rintro ⟨hx, hne⟩
            rw [← PiNat.range_prependWord] at hx; obtain ⟨w, rfl⟩ := hx
            refine ⟨fun hfix ↦ hne ?_, PiNat.prependWord_mem_wordCylinder u w⟩
            change mkTreePair D R σ • PiNat.prependWord (D.leafAddr i) w = _ at hfix
            rw [mkTreePair_smul_prependWord] at hfix
            change PiNat.prependWord v w = PiNat.prependWord u w at hfix
            rw [← hγ_eq, PiNat.prependWord_append, PiNat.prependWord_inj,
              prependWord_eq_self_iff_periodicSeq hγ] at hfix
            rw [hfix]; exact Set.mem_singleton _
        rw [hinter, closure_wordCylinder_diff_singleton]
      · have hγ : γ ≠ [] := fun h0 ↦ huv (by simp only [h0, List.append_nil] at hγ_eq; exact hγ_eq)
        have hinter : movedSet (mkTreePair D R σ) ∩ PiNat.wordCylinder u =
            PiNat.wordCylinder u \ {PiNat.prependWord u (periodicSeq γ hγ)} := by
          ext x; constructor
          · rintro ⟨hx_mov, hx⟩
            rw [← PiNat.range_prependWord] at hx; obtain ⟨w, rfl⟩ := hx
            refine ⟨PiNat.prependWord_mem_wordCylinder u w, fun heq ↦ hx_mov ?_⟩
            obtain rfl := PiNat.prependWord_injective u heq
            change mkTreePair D R σ • PiNat.prependWord (D.leafAddr i) _ = _
            rw [mkTreePair_smul_prependWord]
            change PiNat.prependWord v _ = PiNat.prependWord u _
            conv_rhs => rw [← hγ_eq, PiNat.prependWord_append, prependWord_periodicSeq]
          · rintro ⟨hx, hne⟩
            rw [← PiNat.range_prependWord] at hx; obtain ⟨w, rfl⟩ := hx
            refine ⟨fun hfix ↦ hne ?_, PiNat.prependWord_mem_wordCylinder u w⟩
            change mkTreePair D R σ • PiNat.prependWord (D.leafAddr i) w = _ at hfix
            rw [mkTreePair_smul_prependWord] at hfix
            change PiNat.prependWord v w = PiNat.prependWord u w at hfix
            conv_rhs at hfix => rw [← hγ_eq, PiNat.prependWord_append]
            rw [PiNat.prependWord_inj, eq_comm, prependWord_eq_self_iff_periodicSeq hγ] at hfix
            rw [hfix]; exact Set.mem_singleton _
        rw [hinter, closure_wordCylinder_diff_singleton]

/-- The topological (clopen) support `closure (movedSet g)` of `g : ThompsonGroupV` in Cantor
space `ℕ → Bool`. -/
def clopenSupport (g : ThompsonGroupV) : Set (ℕ → Bool) :=
  closure (movedSet g)

/-- Definitional expansion of `ThompsonGroupV.clopenSupport`. -/
theorem clopenSupport_def (g : ThompsonGroupV) : clopenSupport g = closure (movedSet g) := by rfl

/-- The open moved-point set `movedSet g` is contained in `clopenSupport g`. -/
theorem movedSet_subset_clopenSupport (g : ThompsonGroupV) : movedSet g ⊆ clopenSupport g :=
  subset_closure

@[simp] theorem clopenSupport_one : clopenSupport 1 = ∅ := by
  simp [clopenSupport]

/-- `clopenSupport g` is empty if and only if `g = 1`. -/
@[simp] theorem clopenSupport_eq_empty_iff {g : ThompsonGroupV} : clopenSupport g = ∅ ↔ g = 1 := by
  rw [clopenSupport, closure_empty_iff, movedSet_eq_empty_iff]

@[simp] theorem clopenSupport_inv (g : ThompsonGroupV) :
    clopenSupport g⁻¹ = clopenSupport g := by
  simp [clopenSupport]

/-- Conjugation equivariance of `clopenSupport`:
`clopenSupport (g * h * g⁻¹) = g • clopenSupport h`. -/
theorem clopenSupport_conj (g h : ThompsonGroupV) :
    clopenSupport (g * h * g⁻¹) = g • clopenSupport h := by
  rw [clopenSupport, movedSet_conj, clopenSupport]
  exact ((g : (ℕ → Bool) ≃ₜ (ℕ → Bool)).image_closure (movedSet h)).symm

/-- Explicit cone-union formula for `clopenSupport (mkTreePair D R σ)`: it is the union of the
domain leaf cones `PiNat.wordCylinder (D.leafAddr i)` for which `R.leafAddr (σ i) ≠ D.leafAddr i`.
-/
theorem clopenSupport_mkTreePair (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    clopenSupport (mkTreePair D R σ) =
      ⋃ i ∈ {i : Fin D.numLeaves | R.leafAddr (σ i) ≠ D.leafAddr i},
        PiNat.wordCylinder (D.leafAddr i) := by
  have hdecomp : movedSet (mkTreePair D R σ) =
      ⋃ i : Fin D.numLeaves,
        movedSet (mkTreePair D R σ) ∩ PiNat.wordCylinder (D.leafAddr i) := by
    rw [← Set.inter_iUnion, D.iUnion_wordCylinder_leafAddr, Set.inter_univ]
  rw [clopenSupport, hdecomp, closure_iUnion_of_finite]
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, closure_movedSet_inter_wordCylinder_leafAddr]
  constructor
  · rintro ⟨i, hi⟩
    by_cases heq : R.leafAddr (σ i) = D.leafAddr i
    · simp [heq] at hi
    · exact ⟨i, heq, by simpa [heq] using hi⟩
  · rintro ⟨i, hne, hx⟩
    exact ⟨i, by simpa [hne] using hx⟩

/-- For every `g : ThompsonGroupV`, `clopenSupport g` is clopen in Cantor space `ℕ → Bool`. -/
theorem isClopen_clopenSupport (g : ThompsonGroupV) : IsClopen (clopenSupport g) := by
  obtain ⟨D, R, σ, rfl⟩ := exists_mkTreePair g
  rw [clopenSupport_mkTreePair]
  exact (Set.toFinite _).isClopen_biUnion fun i _ ↦ PiNat.isClopen_wordCylinder (D.leafAddr i)

/-- `clopenSupport g` is open in `ℕ → Bool`. -/
theorem isOpen_clopenSupport (g : ThompsonGroupV) : IsOpen (clopenSupport g) :=
  (isClopen_clopenSupport g).isOpen

/-- `clopenSupport g` is closed in `ℕ → Bool`. -/
theorem isClosed_clopenSupport (g : ThompsonGroupV) : IsClosed (clopenSupport g) :=
  isClosed_closure

/-- `HasSmallSupport g` states that `movedSet g ≠ Set.univ`, i.e., `g` fixes at least one point of
Cantor space `ℕ → Bool`. -/
def HasSmallSupport (g : ThompsonGroupV) : Prop :=
  movedSet g ≠ Set.univ

/-- Definitional expansion of `ThompsonGroupV.HasSmallSupport`. -/
theorem hasSmallSupport_def (g : ThompsonGroupV) :
    HasSmallSupport g = (movedSet g ≠ Set.univ) := by rfl

@[simp, grind =] theorem hasSmallSupport_iff {g : ThompsonGroupV} :
    HasSmallSupport g ↔ movedSet g ≠ Set.univ := Iff.rfl

/-- `HasSmallClopenSupport g` states that the clopen topological support `clopenSupport g` is a
proper subset of Cantor space `ℕ → Bool`. -/
def HasSmallClopenSupport (g : ThompsonGroupV) : Prop :=
  clopenSupport g ≠ Set.univ

/-- Definitional expansion of `ThompsonGroupV.HasSmallClopenSupport`. -/
theorem hasSmallClopenSupport_def (g : ThompsonGroupV) :
    HasSmallClopenSupport g = (clopenSupport g ≠ Set.univ) := by rfl

@[simp, grind =] theorem hasSmallClopenSupport_iff {g : ThompsonGroupV} :
    HasSmallClopenSupport g ↔ clopenSupport g ≠ Set.univ := Iff.rfl

/-- `HasSmallClopenSupport g` implies `HasSmallSupport g`. -/
theorem HasSmallClopenSupport.hasSmallSupport {g : ThompsonGroupV}
    (h : HasSmallClopenSupport g) : HasSmallSupport g := by
  intro hmov
  apply h
  rw [clopenSupport, hmov, closure_univ]

/-- An element `g : ThompsonGroupV` has small clopen support if and only if there exists a binary
word `γ : List Bool` whose entire Cantor cone `PiNat.wordCylinder γ` is fixed pointwise by `g`. -/
theorem hasSmallClopenSupport_iff_exists_wordCylinder_fixed {g : ThompsonGroupV} :
    HasSmallClopenSupport g ↔
      ∃ γ : List Bool, ∀ w : ℕ → Bool, g • PiNat.prependWord γ w = PiNat.prependWord γ w := by
  constructor
  · intro hsmall
    obtain ⟨D, R, σ, rfl⟩ := exists_mkTreePair g
    by_contra! hall
    apply hsmall
    rw [clopenSupport_mkTreePair]
    refine Set.eq_univ_of_forall fun x ↦ ?_
    let i := D.leafIdx x
    have hne : R.leafAddr (σ i) ≠ D.leafAddr i := by
      intro heq
      obtain ⟨w, hw⟩ := hall (D.leafAddr i)
      exact hw (by rw [mkTreePair_smul_prependWord, heq])
    exact Set.mem_biUnion hne (D.mem_wordCylinder_leafAddr_leafIdx x)
  · rintro ⟨γ, hγ⟩ hclopen
    have hsub : movedSet g ⊆ (PiNat.wordCylinder γ)ᶜ := by
      rintro x hx hxγ
      rw [← PiNat.range_prependWord] at hxγ; obtain ⟨w, rfl⟩ := hxγ
      exact hx (hγ w)
    have hcl : clopenSupport g ⊆ (PiNat.wordCylinder γ)ᶜ :=
      closure_minimal hsub (PiNat.isOpen_wordCylinder γ).isClosed_compl
    rw [hclopen] at hcl
    exact hcl (Set.mem_univ _) (PiNat.prependWord_mem_wordCylinder γ fun _ ↦ false)

private def dyadicShiftDom : BinaryTree Unit := .nil △ (.nil △ .nil)

private def dyadicShiftRan : BinaryTree Unit := (.nil △ .nil) △ .nil

/-- The standard dyadic shift in Thompson's group $F$, defined via the 3-leaf tree pair mapping
`0 w ↦ 00 w`, `10 w ↦ 01 w`, and `11 w ↦ 1 w`. -/
def dyadicShiftF : ThompsonGroupV :=
  mkTreePair dyadicShiftDom dyadicShiftRan (finCongr (by decide))

/-- Definitional expansion of `ThompsonGroupV.dyadicShiftF`. -/
theorem dyadicShiftF_def :
    dyadicShiftF =
      mkTreePair (.nil △ (.nil △ .nil)) ((.nil △ .nil) △ .nil) (finCongr (by decide)) := by
  rfl

@[simp, grind =] theorem dyadicShiftF_smul_prependWord_false (w : ℕ → Bool) :
    dyadicShiftF • PiNat.prependWord [false] w = PiNat.prependWord [false, false] w := by
  have h := mkTreePair_smul_prependWord dyadicShiftDom dyadicShiftRan
    (finCongr (by decide : dyadicShiftDom.numLeaves = dyadicShiftRan.numLeaves)) ⟨0, by decide⟩ w
  have hd : dyadicShiftDom.leafAddr ⟨0, by decide⟩ = [false] := by decide
  have hr : dyadicShiftRan.leafAddr
      (finCongr (by decide : dyadicShiftDom.numLeaves = dyadicShiftRan.numLeaves) ⟨0, by decide⟩) =
      [false, false] := by decide
  rw [hd, hr] at h; exact h

@[simp, grind =] theorem dyadicShiftF_smul_prependWord_true_false (w : ℕ → Bool) :
    dyadicShiftF • PiNat.prependWord [true, false] w = PiNat.prependWord [false, true] w := by
  have h := mkTreePair_smul_prependWord dyadicShiftDom dyadicShiftRan
    (finCongr (by decide : dyadicShiftDom.numLeaves = dyadicShiftRan.numLeaves)) ⟨1, by decide⟩ w
  have hd : dyadicShiftDom.leafAddr ⟨1, by decide⟩ = [true, false] := by decide
  have hr : dyadicShiftRan.leafAddr
      (finCongr (by decide : dyadicShiftDom.numLeaves = dyadicShiftRan.numLeaves) ⟨1, by decide⟩) =
      [false, true] := by decide
  rw [hd, hr] at h; exact h

@[simp, grind =] theorem dyadicShiftF_smul_prependWord_true_true (w : ℕ → Bool) :
    dyadicShiftF • PiNat.prependWord [true, true] w = PiNat.prependWord [true] w := by
  have h := mkTreePair_smul_prependWord dyadicShiftDom dyadicShiftRan
    (finCongr (by decide : dyadicShiftDom.numLeaves = dyadicShiftRan.numLeaves)) ⟨2, by decide⟩ w
  have hd : dyadicShiftDom.leafAddr ⟨2, by decide⟩ = [true, true] := by decide
  have hr : dyadicShiftRan.leafAddr
      (finCongr (by decide : dyadicShiftDom.numLeaves = dyadicShiftRan.numLeaves) ⟨2, by decide⟩) =
      [true] := by decide
  rw [hd, hr] at h; exact h

/-- `dyadicShiftF` belongs to Thompson's group $F$ (`thompsonF`). -/
theorem dyadicShiftF_mem_thompsonF : dyadicShiftF ∈ thompsonF := by
  change mkTreePair dyadicShiftDom dyadicShiftRan
    (finCongr (by decide : dyadicShiftDom.numLeaves = dyadicShiftRan.numLeaves)) ∈ thompsonF
  rw [mkTreePair_mem_thompsonF_iff, isOrderEquiv_iff]
  intro i; rfl

private lemma const_bool_eq_prependWord (b : Bool) (u : List Bool) (hu : ∀ a ∈ u, a = b) :
    PiNat.prependWord u (fun _ ↦ b) = fun _ ↦ b := by
  ext n
  rcases lt_or_ge n u.length with hn | hn
  · rw [PiNat.prependWord_apply_of_lt hn]; exact hu _ (List.getElem_mem hn)
  · rw [PiNat.prependWord_apply_of_le hn]

/-- The moved-point set of `dyadicShiftF` is the complement of the two constant sequences
`fun _ ↦ false` and `fun _ ↦ true`. -/
theorem movedSet_dyadicShiftF :
    movedSet dyadicShiftF = ({(fun _ ↦ false), (fun _ ↦ true)} : Set (ℕ → Bool))ᶜ := by
  have hD0 : dyadicShiftDom.leafAddr ⟨0, by decide⟩ = [false] := by decide
  have hD1 : dyadicShiftDom.leafAddr ⟨1, by decide⟩ = [true, false] := by decide
  have hD2 : dyadicShiftDom.leafAddr ⟨2, by decide⟩ = [true, true] := by decide
  ext x
  simp only [mem_movedSet_iff, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    not_iff_not]
  constructor
  · intro hfix
    rw [← dyadicShiftDom.prependWord_leafAddr_leafTail x] at hfix ⊢
    generalize dyadicShiftDom.leafIdx x = i at hfix ⊢
    generalize dyadicShiftDom.leafTail x = w at hfix ⊢
    fin_cases i
    · rw [hD0] at hfix ⊢
      rw [dyadicShiftF_smul_prependWord_false,
        show [false, false] = [false] ++ [false] from rfl, PiNat.prependWord_append] at hfix
      have hw : PiNat.prependWord [false] w = w := PiNat.prependWord_injective [false] hfix
      have hper : w = fun _ ↦ false := by
        rw [(prependWord_eq_self_iff_periodicSeq (by decide)).mp hw]; ext n; simp [periodicSeq]
      left; rw [hper]; exact const_bool_eq_prependWord false [false] (by simp)
    · rw [hD1] at hfix; rw [dyadicShiftF_smul_prependWord_true_false] at hfix
      have h0 := congrFun hfix 0
      rw [PiNat.prependWord_apply_of_lt (by decide),
        PiNat.prependWord_apply_of_lt (by decide)] at h0; simp at h0
    · rw [hD2] at hfix ⊢
      rw [dyadicShiftF_smul_prependWord_true_true,
        show [true, true] = [true] ++ [true] from rfl, PiNat.prependWord_append] at hfix
      have hw : PiNat.prependWord [true] w = w := (PiNat.prependWord_injective [true] hfix).symm
      have hper : w = fun _ ↦ true := by
        rw [(prependWord_eq_self_iff_periodicSeq (by decide)).mp hw]; ext n; simp [periodicSeq]
      right; rw [hper]; exact const_bool_eq_prependWord true [true, true] (by simp)
  · rintro (rfl | rfl)
    · conv_lhs => arg 2; rw [← const_bool_eq_prependWord false [false] (by simp)]
      rw [dyadicShiftF_smul_prependWord_false,
        const_bool_eq_prependWord false [false, false] (by simp)]
    · conv_lhs => arg 2; rw [← const_bool_eq_prependWord true [true, true] (by simp)]
      rw [dyadicShiftF_smul_prependWord_true_true,
        const_bool_eq_prependWord true [true] (by simp)]

/-- The clopen support of `dyadicShiftF` is all of Cantor space `Set.univ`. -/
@[simp] theorem clopenSupport_dyadicShiftF : clopenSupport dyadicShiftF = Set.univ := by
  change clopenSupport (mkTreePair dyadicShiftDom dyadicShiftRan
    (finCongr (by decide : dyadicShiftDom.numLeaves = dyadicShiftRan.numLeaves))) = Set.univ
  rw [clopenSupport_mkTreePair]
  refine Set.eq_univ_of_forall fun x ↦ ?_
  let i := dyadicShiftDom.leafIdx x
  have hne : dyadicShiftRan.leafAddr
      (finCongr (by decide : dyadicShiftDom.numLeaves = dyadicShiftRan.numLeaves) i) ≠
      dyadicShiftDom.leafAddr i := by
    rcases i with ⟨iv, hiv⟩
    have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by
      have h3 : dyadicShiftDom.numLeaves = 3 := by decide
      omega
    rcases this with rfl | rfl | rfl
    · rw [show (⟨0, hiv⟩ : Fin dyadicShiftDom.numLeaves) = ⟨0, by decide⟩ from rfl]; decide
    · rw [show (⟨1, hiv⟩ : Fin dyadicShiftDom.numLeaves) = ⟨1, by decide⟩ from rfl]; decide
    · rw [show (⟨2, hiv⟩ : Fin dyadicShiftDom.numLeaves) = ⟨2, by decide⟩ from rfl]; decide
  exact Set.mem_biUnion hne (dyadicShiftDom.mem_wordCylinder_leafAddr_leafIdx x)

/-- The moved-point set `movedSet dyadicShiftF` is not closed in `ℕ → Bool`. -/
theorem not_isClosed_movedSet_dyadicShiftF : ¬ IsClosed (movedSet dyadicShiftF) := by
  intro hcl
  have heq : clopenSupport dyadicShiftF = movedSet dyadicShiftF := hcl.closure_eq
  rw [clopenSupport_dyadicShiftF, movedSet_dyadicShiftF] at heq
  have hmem : (fun _ : ℕ ↦ false) ∈ (Set.univ : Set (ℕ → Bool)) := Set.mem_univ _
  rw [heq] at hmem; simp at hmem

/-- The moved-point set `movedSet dyadicShiftF` is not clopen in `ℕ → Bool`. -/
theorem not_isClopen_movedSet_dyadicShiftF : ¬ IsClopen (movedSet dyadicShiftF) :=
  fun h ↦ not_isClosed_movedSet_dyadicShiftF h.isClosed

/-! ### 2. Symmetric tree permutations and finite-order characterization -/

/-- The symmetric tree-permutation homomorphism `Equiv.Perm (Fin D.numLeaves) →* ThompsonGroupV`
sending `σ` to `mkTreePair D D σ`. -/
def treePerm (D : BinaryTree Unit) : Equiv.Perm (Fin D.numLeaves) →* ThompsonGroupV where
  toFun σ := mkTreePair D D σ
  map_one' := mkTreePair_refl D
  map_mul' τ σ := (mkTreePair_mul_same D D D σ τ).symm

/-- Definitional expansion of `ThompsonGroupV.treePerm`. -/
theorem treePerm_def (D : BinaryTree Unit) (σ : Equiv.Perm (Fin D.numLeaves)) :
    treePerm D σ = mkTreePair D D σ := by rfl

/-- Pointwise formula for `ThompsonGroupV.treePerm`. -/
theorem treePerm_apply (D : BinaryTree Unit) (σ : Equiv.Perm (Fin D.numLeaves)) :
    treePerm D σ = mkTreePair D D σ := by rfl

@[simp, grind =] theorem treePerm_smul_prependWord (D : BinaryTree Unit)
    (σ : Equiv.Perm (Fin D.numLeaves)) (i : Fin D.numLeaves) (w : ℕ → Bool) :
    treePerm D σ • PiNat.prependWord (D.leafAddr i) w =
      PiNat.prependWord (D.leafAddr (σ i)) w :=
  mkTreePair_smul_prependWord D D σ i w

/-- For every planar binary tree `D`, `treePerm D` is injective. -/
theorem treePerm_injective (D : BinaryTree Unit) : Function.Injective (treePerm D) :=
  fun _ _ h ↦ mkTreePair_inj_right.mp h

@[simp, grind =] theorem treePerm_inj {D : BinaryTree Unit}
    {σ τ : Equiv.Perm (Fin D.numLeaves)} : treePerm D σ = treePerm D τ ↔ σ = τ :=
  (treePerm_injective D).eq_iff

@[simp] theorem orderOf_treePerm (D : BinaryTree Unit) (σ : Equiv.Perm (Fin D.numLeaves)) :
    orderOf (treePerm D σ) = orderOf σ :=
  orderOf_injective (treePerm D) (treePerm_injective D) σ

/-- Every symmetric tree permutation `treePerm D σ` has finite order in `ThompsonGroupV`. -/
theorem isOfFinOrder_treePerm (D : BinaryTree Unit) (σ : Equiv.Perm (Fin D.numLeaves)) :
    IsOfFinOrder (treePerm D σ) :=
  (treePerm D).isOfFinOrder (isOfFinOrder_of_finite σ)

@[simp] theorem treePerm_mem_thompsonF_iff {D : BinaryTree Unit}
    {σ : Equiv.Perm (Fin D.numLeaves)} : treePerm D σ ∈ thompsonF ↔ σ = 1 :=
  mkTreePair_mem_thompsonF_iff.trans isOrderEquiv_iff_eq_refl

/-- The moved-point set of `treePerm D σ` is the union of `PiNat.wordCylinder (D.leafAddr i)` over
all moved leaf indices `σ i ≠ i`. -/
theorem movedSet_treePerm (D : BinaryTree Unit) (σ : Equiv.Perm (Fin D.numLeaves)) :
    movedSet (treePerm D σ) =
      ⋃ i ∈ {i : Fin D.numLeaves | σ i ≠ i}, PiNat.wordCylinder (D.leafAddr i) := by
  ext x
  rw [← D.prependWord_leafAddr_leafTail x]
  generalize D.leafIdx x = i; generalize D.leafTail x = w
  simp only [mem_movedSet_iff, treePerm_smul_prependWord, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · intro hne; exact ⟨i, fun heq ↦ hne (by rw [heq]), PiNat.prependWord_mem_wordCylinder _ _⟩
  · rintro ⟨j, hσj, hmem⟩
    obtain rfl : i = j := by
      have := (D.mem_wordCylinder_leafAddr_iff j _).mp hmem; rwa [D.leafIdx_prependWord] at this
    intro hfix
    exact Set.disjoint_left.mp (D.pairwise_disjoint_wordCylinder_leafAddr hσj)
      (hfix ▸ PiNat.prependWord_mem_wordCylinder _ _) (PiNat.prependWord_mem_wordCylinder _ _)

/-- The clopen support of `treePerm D σ` equals the union of `PiNat.wordCylinder (D.leafAddr i)`
over `σ i ≠ i`. -/
theorem clopenSupport_treePerm (D : BinaryTree Unit) (σ : Equiv.Perm (Fin D.numLeaves)) :
    clopenSupport (treePerm D σ) =
      ⋃ i ∈ {i : Fin D.numLeaves | σ i ≠ i}, PiNat.wordCylinder (D.leafAddr i) := by
  simp [treePerm_def, clopenSupport_mkTreePair]

/-- On every symmetric tree permutation `treePerm D σ`, `movedSet` and `clopenSupport` coincide. -/
theorem movedSet_treePerm_eq_clopenSupport (D : BinaryTree Unit)
    (σ : Equiv.Perm (Fin D.numLeaves)) :
    movedSet (treePerm D σ) = clopenSupport (treePerm D σ) :=
  (movedSet_treePerm D σ).trans (clopenSupport_treePerm D σ).symm

/-- For every symmetric tree permutation `treePerm D σ`, `movedSet (treePerm D σ)` is clopen. -/
theorem isClopen_movedSet_treePerm (D : BinaryTree Unit) (σ : Equiv.Perm (Fin D.numLeaves)) :
    IsClopen (movedSet (treePerm D σ)) :=
  movedSet_treePerm_eq_clopenSupport D σ ▸ isClopen_clopenSupport (treePerm D σ)

/-- A tree permutation `treePerm D σ` has small support if and only if `σ` fixes at least one leaf
index `i : Fin D.numLeaves`. -/
theorem hasSmallSupport_treePerm_iff {D : BinaryTree Unit}
    {σ : Equiv.Perm (Fin D.numLeaves)} :
    HasSmallSupport (treePerm D σ) ↔ ∃ i : Fin D.numLeaves, σ i = i := by
  rw [hasSmallSupport_iff, movedSet_treePerm]
  constructor
  · intro hne; by_contra! hall; exact hne (by simpa [hall] using D.iUnion_wordCylinder_leafAddr)
  · rintro ⟨i, hi⟩ huniv
    have hx : PiNat.prependWord (D.leafAddr i) (fun _ ↦ false) ∈
        ⋃ j ∈ {j : Fin D.numLeaves | σ j ≠ j}, PiNat.wordCylinder (D.leafAddr j) :=
      huniv ▸ Set.mem_univ _
    obtain ⟨j, hj_ne, hj_mem⟩ := Set.mem_iUnion₂.mp hx
    have hij : i = j := by
      have := (D.mem_wordCylinder_leafAddr_iff j _).mp hj_mem; rwa [D.leafIdx_prependWord] at this
    exact hj_ne (hij ▸ hi)

private def treeCones (T : BinaryTree Unit) : Set (Set (ℕ → Bool)) :=
  {U | ∃ u ∈ T.leaves, PiNat.wordCylinder u = U}

private lemma mem_treeCones_nil : treeCones .nil = {Set.univ} := by
  ext U; simp [treeCones, eq_comm]

private lemma image_prependWord_wordCylinder (u v : List Bool) :
    PiNat.prependWord u '' PiNat.wordCylinder v = PiNat.wordCylinder (u ++ v) := by
  rw [← PiNat.range_prependWord, ← PiNat.range_prependWord, ← Set.range_comp]
  exact congrArg Set.range (funext fun x ↦ (PiNat.prependWord_append u v x).symm)

private lemma image_prependWord_inter_wordCylinder (b : Bool) (u v : List Bool) :
    PiNat.prependWord [b] '' (PiNat.wordCylinder u ∩ PiNat.wordCylinder v) =
      PiNat.wordCylinder (b :: u) ∩ PiNat.wordCylinder (b :: v) := by
  rw [Set.image_inter (PiNat.prependWord_injective [b]), image_prependWord_wordCylinder,
    image_prependWord_wordCylinder]; rfl

private lemma mem_treeCones_supTree_iff (T₁ T₂ : BinaryTree Unit) (U : Set (ℕ → Bool)) :
    U ∈ treeCones (T₁.supTree T₂) ↔
      U.Nonempty ∧ ∃ U₁ ∈ treeCones T₁, ∃ U₂ ∈ treeCones T₂, U = U₁ ∩ U₂ := by
  induction T₁ using BinaryTree.unitRecOn generalizing T₂ U with
  | base =>
    simp only [BinaryTree.supTree_nil_left, mem_treeCones_nil, Set.mem_singleton_iff,
      exists_eq_left, Set.univ_inter]
    exact ⟨fun ⟨u, hu, hU⟩ ↦ ⟨hU ▸ PiNat.wordCylinder_nonempty u, _, ⟨u, hu, rfl⟩, hU.symm⟩,
      fun ⟨_, _, ⟨u, hu, hU₁⟩, hU₂⟩ ↦ ⟨u, hu, hU₁.trans hU₂.symm⟩⟩
  | ind l₁ r₁ ihl ihr =>
    rcases T₂ with _ | ⟨⟨⟩, l₂, r₂⟩
    · simp only [BinaryTree.supTree_nil_right, mem_treeCones_nil, Set.mem_singleton_iff,
        exists_eq_left, Set.inter_univ]
      exact ⟨fun ⟨u, hu, hU⟩ ↦ ⟨hU ▸ PiNat.wordCylinder_nonempty u, _, ⟨u, hu, rfl⟩, hU.symm⟩,
        fun ⟨_, _, ⟨u, hu, hU₁⟩, hU₂⟩ ↦ ⟨u, hu, hU₁.trans hU₂.symm⟩⟩
    · constructor
      · rintro ⟨w, hw, rfl⟩
        simp only [BinaryTree.supTree_node_node, BinaryTree.leaves_node, List.mem_append,
          List.mem_map] at hw
        rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
        · obtain ⟨_, _, ⟨u₁, hu₁, rfl⟩, _, ⟨u₂, hu₂, rfl⟩, heq⟩ :=
            (ihl l₂ (PiNat.wordCylinder w')).mp ⟨w', hw', rfl⟩
          refine ⟨PiNat.wordCylinder_nonempty _, _, ⟨false :: u₁, by simp [hu₁], rfl⟩,
            _, ⟨false :: u₂, by simp [hu₂], rfl⟩, ?_⟩
          rw [← image_prependWord_inter_wordCylinder, ← heq, image_prependWord_wordCylinder]; rfl
        · obtain ⟨_, _, ⟨u₁, hu₁, rfl⟩, _, ⟨u₂, hu₂, rfl⟩, heq⟩ :=
            (ihr r₂ (PiNat.wordCylinder w')).mp ⟨w', hw', rfl⟩
          refine ⟨PiNat.wordCylinder_nonempty _, _, ⟨true :: u₁, by simp [hu₁], rfl⟩,
            _, ⟨true :: u₂, by simp [hu₂], rfl⟩, ?_⟩
          rw [← image_prependWord_inter_wordCylinder, ← heq, image_prependWord_wordCylinder]; rfl
      · rintro ⟨hne, _, ⟨u₁, hu₁, rfl⟩, _, ⟨u₂, hu₂, rfl⟩, rfl⟩
        simp only [BinaryTree.leaves_node, List.mem_append, List.mem_map] at hu₁ hu₂
        rcases hu₁ with ⟨u₁', hu₁', rfl⟩ | ⟨u₁', hu₁', rfl⟩ <;>
          rcases hu₂ with ⟨u₂', hu₂', rfl⟩ | ⟨u₂', hu₂', rfl⟩
        · rw [← image_prependWord_inter_wordCylinder] at hne ⊢
          obtain ⟨w', hw', hw'_eq⟩ := (ihl l₂ _).mpr ⟨hne.of_image,
            _, ⟨u₁', hu₁', rfl⟩, _, ⟨u₂', hu₂', rfl⟩, rfl⟩
          refine ⟨false :: w', by simp [hw'], ?_⟩
          rw [← hw'_eq, image_prependWord_wordCylinder]; rfl
        · obtain ⟨x, hx₁, hx₂⟩ := hne
          have h0 := (PiNat.mem_wordCylinder_iff.mp hx₁ 0 (by simp)).symm.trans
            (PiNat.mem_wordCylinder_iff.mp hx₂ 0 (by simp))
          simp at h0
        · obtain ⟨x, hx₁, hx₂⟩ := hne
          have h0 := (PiNat.mem_wordCylinder_iff.mp hx₁ 0 (by simp)).symm.trans
            (PiNat.mem_wordCylinder_iff.mp hx₂ 0 (by simp))
          simp at h0
        · rw [← image_prependWord_inter_wordCylinder] at hne ⊢
          obtain ⟨w', hw', hw'_eq⟩ := (ihr r₂ _).mpr ⟨hne.of_image,
            _, ⟨u₁', hu₁', rfl⟩, _, ⟨u₂', hu₂', rfl⟩, rfl⟩
          refine ⟨true :: w', by simp [hw'], ?_⟩
          rw [← hw'_eq, image_prependWord_wordCylinder]; rfl

private def supTreeList : List (BinaryTree Unit) → BinaryTree Unit :=
  List.foldr BinaryTree.supTree .nil

private lemma isRefinement_supTreeList {T : BinaryTree Unit} {L : List (BinaryTree Unit)}
    (hT : T ∈ L) : BinaryTree.IsRefinement T (supTreeList L) := by
  induction L with
  | nil => simp at hT
  | cons B L ih =>
    rcases List.mem_cons.mp hT with rfl | hT
    · exact BinaryTree.isRefinement_supTree_left T (supTreeList L)
    · exact (ih hT).trans (BinaryTree.isRefinement_supTree_right B (supTreeList L))

private lemma mem_treeCones_supTreeList_fin {m : ℕ} (R : Fin m → BinaryTree Unit)
    (U : Set (ℕ → Bool)) :
    U ∈ treeCones (supTreeList ((List.finRange m).map R)) ↔
      U.Nonempty ∧ ∃ W : Fin m → Set (ℕ → Bool), (∀ k, W k ∈ treeCones (R k)) ∧ U = ⋂ k, W k := by
  suffices h : ∀ (l : List (Fin m)) (_hl : l.Nodup),
      U ∈ treeCones (supTreeList (l.map R)) ↔
        U.Nonempty ∧ ∃ W : {k // k ∈ l} → Set (ℕ → Bool),
          (∀ k, W k ∈ treeCones (R k.val)) ∧ U = ⋂ k : {k // k ∈ l}, W k by
    rw [h (List.finRange m) (List.nodup_finRange m)]
    refine and_congr_right fun _ ↦ ⟨fun ⟨W, hW, hU⟩ ↦
      ⟨fun k ↦ W ⟨k, List.mem_finRange k⟩, fun k ↦ hW ⟨k, List.mem_finRange k⟩,
        by rw [hU]; ext x; simp⟩,
      fun ⟨W, hW, hU⟩ ↦ ⟨fun k ↦ W k.val, fun k ↦ hW k.val, by rw [hU]; ext x; simp⟩⟩
  intro l hl
  induction l generalizing U with
  | nil =>
    simp only [List.map_nil, supTreeList, List.foldr_nil, mem_treeCones_nil, Set.mem_singleton_iff]
    exact ⟨fun hU ↦ hU ▸ ⟨⟨fun _ ↦ false, Set.mem_univ _⟩,
        ⟨fun ⟨_, hk⟩ ↦ False.elim (by simp at hk), fun ⟨_, hk⟩ ↦ False.elim (by simp at hk),
          by ext x; simp⟩⟩,
      fun ⟨_, _, _, hU⟩ ↦ by rw [hU]; ext x; simp⟩
  | cons a l ih =>
    obtain ⟨hal, hnodup⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons, supTreeList, List.foldr_cons]
    rw [mem_treeCones_supTree_iff]
    constructor
    · rintro ⟨hne, U₁, hU₁, U₂, hU₂, rfl⟩
      obtain ⟨_, W', hW', rfl⟩ := (ih U₂ hnodup).mp hU₂
      classical
      refine ⟨hne, fun k ↦ if hk : k.val = a then U₁ else
          W' ⟨k.val, (List.mem_cons.mp k.property).resolve_left hk⟩, fun ⟨b, hb⟩ ↦ ?_, ?_⟩
      · by_cases hk : b = a
        · subst hk; simpa using hU₁
        · simpa [hk] using hW' ⟨b, (List.mem_cons.mp hb).resolve_left hk⟩
      · ext x; simp only [Set.mem_inter_iff, Set.mem_iInter, Subtype.forall, List.mem_cons]
        exact ⟨fun ⟨hx₁, hx₂⟩ b hb ↦ hb.elim (fun h ↦ by simp [h, hx₁])
            (fun h ↦ by have hba : b ≠ a := fun e ↦ hal (e ▸ h); simpa [hba] using hx₂ b h),
          fun hall ↦ ⟨by simpa using hall a (.inl rfl), fun b hb ↦ by
            have hba : b ≠ a := fun e ↦ hal (e ▸ hb); simpa [hba] using hall b (.inr hb)⟩⟩
    · rintro ⟨hne, W, hW, rfl⟩
      refine ⟨hne, W ⟨a, List.mem_cons_self⟩, hW ⟨a, List.mem_cons_self⟩,
        ⋂ k : {k // k ∈ l}, W ⟨k.val, List.mem_cons_of_mem a k.property⟩,
        (ih _ hnodup).mpr ⟨?_, fun k ↦ W ⟨k.val, List.mem_cons_of_mem a k.property⟩,
          fun k ↦ hW ⟨k.val, List.mem_cons_of_mem a k.property⟩, rfl⟩, ?_⟩
      · obtain ⟨x, hx⟩ := hne
        exact ⟨x, Set.mem_iInter.mpr fun k ↦
          Set.mem_iInter.mp hx ⟨k.val, List.mem_cons_of_mem a k.property⟩⟩
      · ext x; simp only [Set.mem_inter_iff, Set.mem_iInter, Subtype.forall, List.mem_cons]
        exact ⟨fun hx ↦ ⟨hx a (.inl rfl), fun b hb ↦ hx b (.inr hb)⟩,
          fun ⟨hxa, hxl⟩ b hb ↦ hb.elim (fun h ↦ h ▸ hxa) (hxl b)⟩

private def finSuccMod {m : ℕ} (hm : 0 < m) : Fin m ≃ Fin m where
  toFun k := ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩
  invFun r := ⟨(r.val + (m - 1)) % m, Nat.mod_lt _ hm⟩
  left_inv k := Fin.ext (by
    dsimp only; rw [Nat.mod_add_mod, show k.val + 1 + (m - 1) = k.val + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt])
  right_inv r := Fin.ext (by
    dsimp only; rw [Nat.mod_add_mod, show r.val + (m - 1) + 1 = r.val + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt])

private lemma pow_eq_pow_mod {M : Type*} [Monoid M] {x : M} {m : ℕ} (hx : x ^ m = 1) (n : ℕ) :
    x ^ n = x ^ (n % m) := by
  conv_lhs => rw [← Nat.div_add_mod n m, pow_add, pow_mul, hx, one_pow, one_mul]

/-- **Tree-permutation characterization of finite-order elements of $V$**: an element
`g : ThompsonGroupV` has finite order in `ThompsonGroupV` if and only if `g = treePerm D σ` for
some planar binary tree `D : BinaryTree Unit` and leaf permutation
`σ : Equiv.Perm (Fin D.numLeaves)`. -/
theorem isOfFinOrder_iff_exists_treePerm {g : ThompsonGroupV} :
    IsOfFinOrder g ↔
      ∃ (D : BinaryTree Unit) (σ : Equiv.Perm (Fin D.numLeaves)), treePerm D σ = g := by
  refine ⟨fun hg ↦ ?_, fun ⟨D, σ, h⟩ ↦ h ▸ isOfFinOrder_treePerm D σ⟩
  obtain ⟨m, hm, hgm⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  obtain ⟨D₁, R₁, σ₁, rfl⟩ := exists_mkTreePair g
  let g₀ : ThompsonGroupV := mkTreePair D₁ R₁ σ₁
  have hg₀m : g₀ ^ m = 1 := hgm
  let hpow (k : Fin m) := exists_mkTreePair (g₀ ^ k.val)
  let Dpow (k : Fin m) : BinaryTree Unit := (hpow k).choose
  let Rpow (k : Fin m) : BinaryTree Unit := (hpow k).choose_spec.choose
  let σpow (k : Fin m) := (hpow k).choose_spec.choose_spec.choose
  have hpow_eq (k : Fin m) : mkTreePair (Dpow k) (Rpow k) (σpow k) = g₀ ^ k.val :=
    (hpow k).choose_spec.choose_spec.choose_spec
  let T₀ : BinaryTree Unit := D₁.supTree (supTreeList ((List.finRange m).map Dpow))
  have hD₁_T₀ : BinaryTree.IsRefinement D₁ T₀ := BinaryTree.isRefinement_supTree_left D₁ _
  have hDpow_T₀ (k : Fin m) : BinaryTree.IsRefinement (Dpow k) T₀ :=
    (isRefinement_supTreeList (List.mem_map_of_mem (List.mem_finRange k))).trans
      (BinaryTree.isRefinement_supTree_right D₁ _)
  let href (k : Fin m) := exists_refinement_treePair (Rpow k) (σpow k) (hDpow_T₀ k)
  let Rimg (k : Fin m) : BinaryTree Unit := (href k).choose
  let σimg (k : Fin m) : Fin T₀.numLeaves ≃ Fin (Rimg k).numLeaves :=
    (href k).choose_spec.choose_spec.choose
  have hRimg_hom (k : Fin m) :
      treePairHomeomorph T₀ (Rimg k) (σimg k) = ((g₀ ^ k.val : ThompsonGroupV) : _ ≃ₜ _) := by
    rw [(href k).choose_spec.choose_spec.choose_spec.1, ← coe_mkTreePair, hpow_eq]
  have hRimg_zero : Rimg ⟨0, hm⟩ = T₀ := by
    apply range_eq_of_treePairHomeomorph_eq (D := T₀) (σ₁ := σimg ⟨0, hm⟩) (σ₂ := Equiv.refl _)
    rw [hRimg_hom ⟨0, hm⟩, pow_zero, Subgroup.coe_one, treePairHomeomorph_refl]
  let φ : (ℕ → Bool) ≃ₜ (ℕ → Bool) := (g₀ : (ℕ → Bool) ≃ₜ (ℕ → Bool))
  have hφ_eq : φ = treePairHomeomorph D₁ R₁ σ₁ := coe_mkTreePair D₁ R₁ σ₁
  have hφm : φ ^ m = 1 := by
    change ((g₀ : (ℕ → Bool) ≃ₜ (ℕ → Bool)) ^ m) = 1
    rw [← Subgroup.coe_pow, hg₀m, Subgroup.coe_one]
  have hcones_Rimg (k : Fin m) (U : Set (ℕ → Bool)) :
      U ∈ treeCones (Rimg k) ↔ ∃ V ∈ treeCones T₀, U = (φ ^ k.val) '' V := by
    have hcoe : (φ ^ k.val : (ℕ → Bool) ≃ₜ (ℕ → Bool)) =
        treePairHomeomorph T₀ (Rimg k) (σimg k) := by
      rw [hRimg_hom]; exact (Subgroup.coe_pow thompsonVSubgroup g₀ k.val).symm
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨j, rfl⟩ := BinaryTree.mem_leaves_iff_exists_leafAddr.mp hv
      refine ⟨PiNat.wordCylinder (T₀.leafAddr ((σimg k).symm j)),
        ⟨_, T₀.leafAddr_mem_leaves _, rfl⟩, ?_⟩
      rw [hcoe, image_treePairHomeomorph_wordCylinder, Equiv.apply_symm_apply]
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      obtain ⟨i, rfl⟩ := BinaryTree.mem_leaves_iff_exists_leafAddr.mp hu
      refine ⟨(Rimg k).leafAddr (σimg k i), (Rimg k).leafAddr_mem_leaves _, ?_⟩
      rw [hcoe, image_treePairHomeomorph_wordCylinder]
  let D : BinaryTree Unit := supTreeList ((List.finRange m).map Rimg)
  have hT₀_D : BinaryTree.IsRefinement T₀ D :=
    hRimg_zero ▸ isRefinement_supTreeList (List.mem_map_of_mem (List.mem_finRange ⟨0, hm⟩))
  obtain ⟨Rstar, _, σstar, hstar_hom, _, _, _⟩ :=
    exists_refinement_treePair R₁ σ₁ (hD₁_T₀.trans hT₀_D)
  have hstar_mk : mkTreePair D Rstar σstar = g₀ :=
    Subtype.ext (by rw [coe_mkTreePair, hstar_hom, ← hφ_eq])
  have hsub : Rstar.leaves.toFinset ⊆ D.leaves.toFinset := by
    intro v hv; rw [List.mem_toFinset] at hv ⊢
    obtain ⟨j, rfl⟩ := BinaryTree.mem_leaves_iff_exists_leafAddr.mp hv
    let i := σstar.symm j
    have hcone_D : PiNat.wordCylinder (D.leafAddr i) ∈ treeCones D :=
      ⟨D.leafAddr i, D.leafAddr_mem_leaves i, rfl⟩
    obtain ⟨_, W, hW, hW_eq⟩ := (mem_treeCones_supTreeList_fin Rimg _).mp hcone_D
    choose V hV_mem hW_V using fun k ↦ (hcones_Rimg k (W k)).mp (hW k)
    have himg_eq :
        PiNat.wordCylinder (Rstar.leafAddr j) = φ '' PiNat.wordCylinder (D.leafAddr i) := by
      have hj : j = σstar i := (σstar.apply_symm_apply j).symm
      rw [hj, ← image_treePairHomeomorph_wordCylinder D Rstar σstar i, hstar_hom, ← hφ_eq]
    have himg_D : PiNat.wordCylinder (Rstar.leafAddr j) ∈ treeCones D := by
      rw [mem_treeCones_supTreeList_fin]
      refine ⟨PiNat.wordCylinder_nonempty _,
        fun r ↦ (φ ^ r.val) '' V ((finSuccMod hm).symm r), fun r ↦ (hcones_Rimg r _).mpr
          ⟨_, hV_mem _, rfl⟩, ?_⟩
      rw [himg_eq, hW_eq, Set.image_iInter φ.bijective]
      have hstep (k : Fin m) : φ '' W k = (φ ^ (finSuccMod hm k).val) '' V k := by
        rw [hW_V k, ← Set.image_comp]
        have hcomp : (φ : (ℕ → Bool) → (ℕ → Bool)) ∘ (φ ^ k.val : _ ≃ₜ _) =
            ((φ * φ ^ k.val : _ ≃ₜ _) : (ℕ → Bool) → (ℕ → Bool)) := rfl
        rw [hcomp, ← pow_succ', pow_eq_pow_mod hφm (k.val + 1)]; rfl
      simp_rw [hstep]; ext x; simp only [Set.mem_iInter]
      exact ⟨fun hx r ↦ by simpa using hx ((finSuccMod hm).symm r),
        fun hx k ↦ by simpa using hx (finSuccMod hm k)⟩
    obtain ⟨u, hu, hu_eq⟩ := himg_D
    have hlen₁ := (PiNat.wordCylinder_subset_wordCylinder_iff.mp hu_eq.subset).length_le
    rwa [← (PiNat.wordCylinder_subset_wordCylinder_iff.mp hu_eq.symm.subset).eq_of_length_le hlen₁]
  have hcard : D.leaves.toFinset.card ≤ Rstar.leaves.toFinset.card := by
    rw [D.card_leaves_toFinset, Rstar.card_leaves_toFinset]
    exact (Fintype.card_fin D.numLeaves ▸ Fintype.card_fin Rstar.numLeaves ▸
      Fintype.card_congr σstar).le
  have hRstar_eq : Rstar = D :=
    BinaryTree.leaves_toFinset_injective (Finset.eq_of_subset_of_card_le hsub hcard)
  subst hRstar_eq; exact ⟨D, σstar, hstar_mk⟩

/-- For any finite-order element `g : ThompsonGroupV`, `movedSet g` equals `clopenSupport g`. -/
theorem movedSet_eq_clopenSupport_of_isOfFinOrder {g : ThompsonGroupV} (hg : IsOfFinOrder g) :
    movedSet g = clopenSupport g := by
  obtain ⟨D, σ, rfl⟩ := isOfFinOrder_iff_exists_treePerm.mp hg
  exact movedSet_treePerm_eq_clopenSupport D σ

/-- For any finite-order element `g : ThompsonGroupV`, `movedSet g` is clopen in `ℕ → Bool`. -/
theorem isClopen_movedSet_of_isOfFinOrder {g : ThompsonGroupV} (hg : IsOfFinOrder g) :
    IsClopen (movedSet g) :=
  movedSet_eq_clopenSupport_of_isOfFinOrder hg ▸ isClopen_clopenSupport g

/-- On finite-order elements of `ThompsonGroupV`, `HasSmallSupport` and `HasSmallClopenSupport`
coincide. -/
theorem hasSmallSupport_iff_hasSmallClopenSupport_of_isOfFinOrder {g : ThompsonGroupV}
    (hg : IsOfFinOrder g) : HasSmallSupport g ↔ HasSmallClopenSupport g := by
  simp [HasSmallSupport, HasSmallClopenSupport, movedSet_eq_clopenSupport_of_isOfFinOrder hg]

/-- **Torsion-freeness of Thompson's group $F$**: every finite-order element of `ThompsonGroupV`
lying in `thompsonF` is trivial. -/
theorem eq_one_of_mem_thompsonF_of_isOfFinOrder {g : ThompsonGroupV}
    (hgF : g ∈ thompsonF) (hg : IsOfFinOrder g) : g = 1 := by
  obtain ⟨D, σ, rfl⟩ := isOfFinOrder_iff_exists_treePerm.mp hg
  obtain rfl : σ = 1 := treePerm_mem_thompsonF_iff.mp hgF
  exact map_one (treePerm D)

end ThompsonGroupV
