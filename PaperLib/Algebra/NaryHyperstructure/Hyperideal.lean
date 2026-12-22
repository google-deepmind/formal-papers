module

public import PaperLib.Algebra.Hyperstructure.Defs
public import PaperLib.Algebra.NaryHyperstructure.Basic
public import PaperLib.Algebra.NaryHyperstructure.Instances
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Fintype.Basic

/-!
# Hyperideals, Finite-Set Products, Subhypergroup Equivalence, and Lattice Structure

This module develops foundational hyperideal theory for commutative Krasner `(m, n)`-hyperrings:

1. **Finite-set binary products (`nmulFinset`)**: order-independent `Finset.fold nmulBin 1`
   calculus, compatibility with `iterNmul` and `nmul`, hyperideal absorption, `haddN`
   distributivity, and preservation under `KrasnerMnHom`.
2. **Hyperideals and smart constructors (`NaryHyperideal`)**: additive `m`-ary subhypergroups closed
   under `n`-ary multiplication in every slot, together with `ofBinary`, `ofSubhypergroup`,
   `exists_hyperideal_eq_iff_subhypergroup`, `SetLike`, `CompleteLattice`, `span`,
   `spanSingleton`, `mem_spanSingleton`, `mem_sup_iff`, and `mem_sSup_of_directedOn`.

## Main declarations
- `NaryHyper.CommKrasnerMnHyperring.nmulFinset`,
  `NaryHyper.CommKrasnerMnHyperring.nmulFinset_univ_eq_nmul`,
  `NaryHyper.CommKrasnerMnHyperring.nmulFinset_univ_eq_iterNmul`,
  `NaryHyper.CommKrasnerMnHyperring.nmulFinset_mem_of_mem`,
  `NaryHyper.CommKrasnerMnHyperring.nmulFinset_haddN`,
  `NaryHyper.KrasnerMnHom.map_nmulFinset`
- `NaryHyper.NaryHyperideal`, `NaryHyper.NaryHyperideal.ofBinary`,
  `NaryHyper.NaryHyperideal.ofSubhypergroup`,
  `NaryHyper.NaryHyperideal.exists_hyperideal_eq_iff_subhypergroup`
- `NaryHyper.NaryHyperideal.instCompleteLattice`, `NaryHyper.NaryHyperideal.span`,
  `NaryHyper.NaryHyperideal.spanSingleton`, `NaryHyper.NaryHyperideal.mem_spanSingleton`,
  `NaryHyper.NaryHyperideal.mem_sup_iff`, `NaryHyper.NaryHyperideal.mem_sSup_of_directedOn`

## References

* Mahdi Anbarloei, *Merging N-hyperideals and J-hyperideals in one frame*, arXiv:2405.01294
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace NaryHyper

/-! ### Private `haddList` Reduction Helpers -/

section HaddListHelpers

private lemma haddList_append_local {H : Type*} [AddCanonicalHypergroup H] (l₁ l₂ : List H) :
    haddList (l₁ ++ l₂) = haddSet (haddList l₁) (haddList l₂) := by
  induction l₁ with
  | nil =>
    rw [List.nil_append, haddList_nil, haddSet_singleton_left]
    apply Set.ext; intro z
    simp only [mem_haddLeft_iff, Polygroup.zero_hadd, Set.mem_singleton_iff]
    exact ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨_, hb, h⟩ ↦ h ▸ hb⟩
  | cons x xs ih =>
    rw [List.cons_append, Polygroup.haddList_cons, Polygroup.haddList_cons, ih,
      ← haddSet_singleton_left, ← haddSet_singleton_left, AddMartyHypergroup.haddSet_assoc]

private lemma haddN_eq_haddList_local {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n] :
    ∀ (k : ℕ) (hk : k ≤ m) (u : Fin m → G),
      (∀ j : Fin m, k ≤ j.val → u j = 0) →
      NaryHyperAdd.haddN u =
        @haddList G (CommKrasnerMnHyperring.toCommKrasnerHyperring G m n).toHyperAdd _
          (List.ofFn fun i : Fin k ↦ u ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) := by
  let _inst := CommKrasnerMnHyperring.toCommKrasnerHyperring G m n
  have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le_m (G := G) (m := m)
  intro k hk; induction k with
  | zero =>
    intro u hsupp
    have hu : u = NaryHyper.singlePad (n := m) 0 0 := by ext j; simp [hsupp j (Nat.zero_le _)]
    rw [hu, CanonicalNaryHypergroup.haddN_zero, List.ofFn_zero, haddList_nil]
  | succ k ih =>
    intro u hsupp
    rcases eq_or_ne k 0 with rfl | hk0
    · have hu : u = NaryHyper.singlePad (n := m) 0 (u ⟨0, by omega⟩) := by
        ext j; rcases j with ⟨_ | j, hj⟩
        · simp
        · simp only [NaryHyper.singlePad_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceIte]
          exact hsupp ⟨j + 1, hj⟩ (by simp)
      rw [hu, CanonicalNaryHypergroup.haddN_zero, List.ofFn_succ, List.ofFn_zero,
        haddList_singleton]
      rfl
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      let i₀ : Fin m := ⟨0, by omega⟩
      let ik : Fin m := ⟨k, hk⟩
      let v : Fin (m + (m - 1)) → G := fun r ↦
        if hr : r.val < k then u ⟨r.val, by omega⟩ else if r.val = m then u ik else 0
      have hsupp' : ∀ j : Fin m, k < j.val → u j = 0 := fun j hj ↦ hsupp j (by omega)
      have hin0 : NaryHyper.innerSlice m i₀ v = Function.update u ik 0 := by
        ext j; have := j.isLt; simp only [NaryHyper.innerSlice_apply, Nat.zero_add, v,
          Function.update_apply, Fin.ext_iff, i₀, ik]
        split_ifs with h1 h2 h3 <;> (simp_all; try omega)
        exact (hsupp' j (by omega)).symm
      have hout0 : ∀ x : G, NaryHyper.outerSlice m i₀ x v =
          NaryHyper.pairPad (n := m) 0 x (u ik) := fun x ↦ by
        ext j; have := j.isLt; simp only [NaryHyper.outerSlice_apply, NaryHyper.pairPad_apply, v,
          i₀, ik]; split_ifs <;> first | rfl | omega
      have hink : NaryHyper.innerSlice m ik v =
          Function.update (fun _ ↦ (0 : G)) ⟨m - k, by omega⟩ (u ik) := by
        ext j; have := j.isLt; simp only [NaryHyper.innerSlice_apply, v, Function.update_apply,
          Fin.ext_iff, ik]; split_ifs <;> first | rfl | omega
      have houtk : NaryHyper.outerSlice m ik (u ik) v = u := by
        ext j; have := j.isLt
        by_cases h1 : j.val < k
        · simp [NaryHyper.outerSlice_apply, v, h1, ik]
        · by_cases h2 : j.val = k
          · rw [show j = ik from Fin.ext h2, NaryHyper.outerSlice_self]
          · have hgt : ik.val < j.val := by dsimp [ik]; omega
            rw [NaryHyper.outerSlice_of_gt (n := m) _ _ hgt]
            simp [v, show ¬ j.val + (m - 1) < k by omega,
              show j.val + (m - 1) ≠ m by omega, (hsupp' j (by omega)).symm]
      have hassoc := CanonicalNaryHypergroup.haddN_assoc i₀ ik v
      rw [hin0, hink, CanonicalNaryHypergroup.haddN_zero_at, Set.biUnion_singleton, houtk] at hassoc
      simp_rw [hout0] at hassoc
      have ih_u := ih (Nat.le_of_lt hk) (Function.update u ik 0) fun j hj ↦ by
        by_cases hjk : j = ik
        · subst hjk; simp
        · rw [Function.update_of_ne hjk]
          exact hsupp j (by have : j.val ≠ k := fun h ↦ hjk (Fin.ext h); omega)
      have hupd_eq : (fun i : Fin k ↦ Function.update u ik 0 ⟨i.val, by omega⟩) =
          fun i : Fin k ↦ u ⟨i.val, by omega⟩ := by
        ext i; rw [Function.update_of_ne (fun h ↦ by
          have hv := congrArg Fin.val h; have := i.isLt; dsimp [ik] at hv; omega)]
      rw [hupd_eq] at ih_u
      have hof : List.ofFn (fun i : Fin (k + 1) ↦ u ⟨i.val, by omega⟩) =
          List.ofFn (fun i : Fin k ↦ u ⟨i.val, by omega⟩) ++ [u ik] := by
        rw [List.ofFn_succ', List.concat_eq_append]; rfl
      rw [← hassoc, ih_u, hof, haddList_append_local, haddList_singleton, haddSet_singleton_right]
      ext z; simp only [Set.mem_iUnion, exists_prop, mem_haddRight_iff]; rfl

private lemma mem_haddList_haddSet {H : Type*} [AddCanonicalHypergroup H] :
    ∀ (l₁ l₂ : List H) (hl : l₁.length = l₂.length) (c : List H) (hc : c.length = l₁.length),
      (∀ i (hi : i < c.length),
        c[i] ∈ HyperAdd.hadd (l₁[i]'(hc ▸ hi)) (l₂[i]'(hl ▸ hc ▸ hi))) →
      haddList c ⊆ haddSet (haddList l₁) (haddList l₂)
  | [], [], _, [], _, _ => by simp
  | a :: l₁, b :: l₂, hl, c₀ :: c, hc, hmem => by
    simp only [List.length_cons, Nat.succ.injEq] at hl hc
    have hc₀ : c₀ ∈ HyperAdd.hadd a b := hmem 0 (by simp)
    have hrest : haddList c ⊆ haddSet (haddList l₁) (haddList l₂) :=
      mem_haddList_haddSet l₁ l₂ hl c hc fun i hi ↦ by
        simpa only [List.getElem_cons_succ] using hmem (i + 1) (Nat.succ_lt_succ hi)
    rw [Polygroup.haddList_cons, Polygroup.haddList_cons, Polygroup.haddList_cons,
      ← haddSet_singleton_left, ← haddSet_singleton_left, ← haddSet_singleton_left]
    intro z hz
    rcases mem_haddSet_iff.mp hz with ⟨u, hu, w, hw, hzw⟩
    rw [Set.mem_singleton_iff] at hu; subst u
    have hmem_z : z ∈ haddSet (HyperAdd.hadd a b) (haddSet (haddList l₁) (haddList l₂)) :=
      mem_haddSet_iff.mpr ⟨c₀, hc₀, w, hrest hw, hzw⟩
    have hassoc : haddSet (haddSet {a} {b}) (haddSet (haddList l₁) (haddList l₂)) =
        haddSet (haddSet {a} (haddList l₁)) (haddSet {b} (haddList l₂)) := by
      rw [AddMartyHypergroup.haddSet_assoc, ← AddMartyHypergroup.haddSet_assoc {b},
        AddCanonicalHypergroup.haddSet_comm {b} (haddList l₁),
        AddMartyHypergroup.haddSet_assoc, ← AddMartyHypergroup.haddSet_assoc]
    rwa [← hassoc, haddSet_singleton_singleton]

end HaddListHelpers

/-! ### Section 1: Finite-Set Binary Products (`nmulFinset`) -/

namespace CommKrasnerMnHyperring

section NmulFinset
variable {G : Type*} {n : ℕ}

/-- Order-independent finite product over a `Finset` using `nmulBin` and `1`. -/
@[expose] def nmulFinset {ι : Type*} [Zero G] [NaryMonoidWithZero G n] [CommNarySemigroup G n]
    (I : Finset ι) (x : ι → G) : G :=
  @Finset.fold _ _ (nmulBin (n := n)) ⟨nmulBin_comm⟩ ⟨nmulBin_assoc⟩ 1 x I

/-- Definitional unfolding of `CommKrasnerMnHyperring.nmulFinset`. -/
lemma nmulFinset_def {ι : Type*} [Zero G] [NaryMonoidWithZero G n] [CommNarySemigroup G n]
    (I : Finset ι) (x : ι → G) :
    nmulFinset (n := n) I x =
      @Finset.fold _ _ (nmulBin (n := n)) ⟨nmulBin_comm⟩ ⟨nmulBin_assoc⟩ 1 x I := rfl

section FoldAPI
variable [Zero G] [NaryMonoidWithZero G n] [CommNarySemigroup G n]

/-- Empty `Finset` product evaluates to `1`. -/
@[simp] theorem nmulFinset_empty {ι : Type*} (x : ι → G) :
    nmulFinset (n := n) (∅ : Finset ι) x = 1 := by
  let _ : Std.Commutative (nmulBin (n := n) (G := G)) := ⟨nmulBin_comm⟩
  let _ : Std.Associative (nmulBin (n := n) (G := G)) := ⟨nmulBin_assoc⟩
  exact Finset.fold_empty

/-- Inserting a fresh element multiplies by `x a`. -/
theorem nmulFinset_insert {ι : Type*} [DecidableEq ι] {I : Finset ι} {a : ι} (ha : a ∉ I)
    (x : ι → G) :
    nmulFinset (n := n) (insert a I) x =
      nmulBin (n := n) (x a) (nmulFinset (n := n) I x) := by
  let _ : Std.Commutative (nmulBin (n := n) (G := G)) := ⟨nmulBin_comm⟩
  let _ : Std.Associative (nmulBin (n := n) (G := G)) := ⟨nmulBin_assoc⟩
  exact Finset.fold_insert ha

/-- Singleton `Finset` product evaluates to `x a`. -/
@[simp] theorem nmulFinset_singleton {ι : Type*} (a : ι) (x : ι → G) :
    nmulFinset (n := n) ({a} : Finset ι) x = x a := by
  let _ : Std.Commutative (nmulBin (n := n) (G := G)) := ⟨nmulBin_comm⟩
  let _ : Std.Associative (nmulBin (n := n) (G := G)) := ⟨nmulBin_assoc⟩
  rw [nmulFinset_def, Finset.fold_singleton, nmulBin_one]

/-- Extracting an element `a ∈ I` factors `nmulFinset I x` as
`nmulBin (x a) (nmulFinset (I.erase a) x)`. -/
theorem nmulFinset_erase {ι : Type*} [DecidableEq ι] {I : Finset ι} {a : ι} (ha : a ∈ I)
    (x : ι → G) :
    nmulFinset (n := n) I x =
      nmulBin (n := n) (x a) (nmulFinset (n := n) (I.erase a) x) := by
  rw [← nmulFinset_insert (Finset.notMem_erase a I), Finset.insert_erase ha]

/-- Disjoint union multiplies `nmulFinset` values. -/
theorem nmulFinset_disjUnion {ι : Type*} {I J : Finset ι} (hIJ : Disjoint I J) (x : ι → G) :
    nmulFinset (n := n) (I.disjUnion J hIJ) x =
      nmulBin (n := n) (nmulFinset (n := n) I x) (nmulFinset (n := n) J x) := by
  let _ : Std.Commutative (nmulBin (n := n) (G := G)) := ⟨nmulBin_comm⟩
  let _ : Std.Associative (nmulBin (n := n) (G := G)) := ⟨nmulBin_assoc⟩
  have h := Finset.fold_disjUnion (op := nmulBin (n := n)) (f := x) (b₁ := 1) (b₂ := 1) hIJ
  rwa [one_nmulBin] at h

/-- Congruence of `nmulFinset` under pointwise agreement on `I`. -/
theorem nmulFinset_congr {ι : Type*} {I J : Finset ι} (hIJ : I = J) {x y : ι → G}
    (hxy : ∀ i ∈ J, x i = y i) :
    nmulFinset (n := n) I x = nmulFinset (n := n) J y := by
  subst hIJ
  let _ : Std.Commutative (nmulBin (n := n) (G := G)) := ⟨nmulBin_comm⟩
  let _ : Std.Associative (nmulBin (n := n) (G := G)) := ⟨nmulBin_assoc⟩
  exact Finset.fold_congr hxy

/-- `nmulFinset` is invariant under injective reindexing (`Finset.map`). -/
theorem nmulFinset_map {ι κ : Type*} (I : Finset ι) (e : ι ↪ κ) (y : κ → G) :
    nmulFinset (n := n) (I.map e) y = nmulFinset (n := n) I (y ∘ e) := by
  let _ : Std.Commutative (nmulBin (n := n) (G := G)) := ⟨nmulBin_comm⟩
  let _ : Std.Associative (nmulBin (n := n) (G := G)) := ⟨nmulBin_assoc⟩
  exact Finset.fold_map

/-- Distributivity of `nmulFinset` over pointwise `nmulBin`. -/
theorem nmulFinset_nmulBin {ι : Type*} (I : Finset ι) (x y : ι → G) :
    nmulBin (n := n) (nmulFinset (n := n) I x) (nmulFinset (n := n) I y) =
      nmulFinset (n := n) I (fun i ↦ nmulBin (n := n) (x i) (y i)) := by
  let _ : Std.Commutative (nmulBin (n := n) (G := G)) := ⟨nmulBin_comm⟩
  let _ : Std.Associative (nmulBin (n := n) (G := G)) := ⟨nmulBin_assoc⟩
  have h := (Finset.fold_op_distrib (op := nmulBin (n := n)) (f := x) (g := y) (s := I)
    (b₁ := 1) (b₂ := 1)).symm
  rwa [one_nmulBin] at h

/-- If any factor `x a` for `a ∈ I` vanishes, then `nmulFinset I x = 0`. -/
theorem nmulFinset_eq_zero_of_mem {ι : Type*} {I : Finset ι} {a : ι} (ha : a ∈ I) {x : ι → G}
    (hxa : x a = 0) : nmulFinset (n := n) I x = 0 := by
  classical
  rw [nmulFinset_erase ha, hxa, zero_nmulBin]

/-- Constant `1` evaluates to `1` under `nmulFinset`. -/
@[simp] theorem nmulFinset_const_one {ι : Type*} (I : Finset ι) :
    nmulFinset (n := n) I (fun _ ↦ (1 : G)) = 1 := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a I ha ih => rw [nmulFinset_insert ha, ih, one_nmulBin]

/-- For `x : Fin k → G`, `nmulFinset Finset.univ x` equals `(List.ofFn x).foldr nmulBin 1`. -/
theorem nmulFinset_univ_eq_list_foldr :
    ∀ (k : ℕ) (x : Fin k → G),
      nmulFinset (n := n) Finset.univ x = (List.ofFn x).foldr (nmulBin (n := n)) 1
  | 0, _ => by simp
  | k + 1, x => by
    rw [Fin.univ_succ, List.ofFn_succ, List.foldr_cons, Finset.cons_eq_insert]
    have hnot : (0 : Fin (k + 1)) ∉
        (Finset.univ : Finset (Fin k)).map ⟨Fin.succ, Fin.succ_injective k⟩ := by
      simp
    rw [nmulFinset_insert hnot, nmulFinset_map]
    exact congrArg (nmulBin (n := n) (x 0)) (nmulFinset_univ_eq_list_foldr k (x ∘ Fin.succ))

/-- On `Fin n`, `nmulFinset Finset.univ x` coincides with `NaryMul.nmul x`. -/
theorem nmulFinset_univ_eq_nmul (x : Fin n → G) :
    nmulFinset (n := n) Finset.univ x = NaryMul.nmul x := by
  rw [nmulFinset_univ_eq_list_foldr, ← nmul_eq_list_foldr]

/-- On `Fin (l * (n - 1) + 1)`, `nmulFinset Finset.univ x` coincides with `iterNmul l x`. -/
theorem nmulFinset_univ_eq_iterNmul (l : ℕ) (x : Fin (l * (n - 1) + 1) → G) :
    nmulFinset (n := n) Finset.univ x = iterNmul (n := n) l x := by
  rw [nmulFinset_univ_eq_list_foldr, ← iterNmul_eq_list_foldr]

end FoldAPI
end NmulFinset
end CommKrasnerMnHyperring

/-! ### Section 2: Hyperideals, Subhypergroup Equivalence, and Complete Lattice Structure -/

/-- A hyperideal of a Krasner `(m, n)`-hyperring `G`: a subset containing `0`, closed under `-`,
`m`-ary hyperaddition `haddN`, and `n`-ary multiplication `nmul` whenever at least one factor lies
in the subset. -/
structure NaryHyperideal (G : Type*) (m n : ℕ) [CanonicalNaryHypergroup G m] [NaryMul G n] where
  /-- Underlying carrier set of the hyperideal. -/
  carrier : Set G
  /-- A hyperideal contains `0`. -/
  zero_mem' : (0 : G) ∈ carrier
  /-- A hyperideal is closed under negation. -/
  neg_mem' : ∀ {x : G}, x ∈ carrier → -x ∈ carrier
  /-- A hyperideal is closed under `m`-ary hyperaddition. -/
  haddN_mem' : ∀ {v : Fin m → G}, (∀ i, v i ∈ carrier) → NaryHyperAdd.haddN v ⊆ carrier
  /-- A hyperideal absorbs `n`-ary multiplication in every slot. -/
  nmul_mem' : ∀ {v : Fin n → G}, (∃ i, v i ∈ carrier) → NaryMul.nmul v ∈ carrier

namespace NaryHyperideal

section SetLikeAPI
variable {G : Type*} {m n : ℕ} [CanonicalNaryHypergroup G m] [NaryMul G n]

/-- Set-like coercion of a `NaryHyperideal` to its carrier set. -/
instance instSetLike : SetLike (NaryHyperideal G m n) G where
  coe A := A.carrier
  coe_injective := fun A B h ↦ by cases A; cases B; congr

/-- Membership in `NaryHyperideal.mk`. -/
@[simp, grind =] theorem mem_mk {s : Set G} {hz} {hn} {ha} {hm} {x : G} :
    x ∈ (⟨s, hz, hn, ha, hm⟩ : NaryHyperideal G m n) ↔ x ∈ s := Iff.rfl

/-- Coercion of `NaryHyperideal.mk` to `Set G`. -/
@[simp] theorem coe_mk {s : Set G} {hz} {hn} {ha} {hm} :
    ((⟨s, hz, hn, ha, hm⟩ : NaryHyperideal G m n) : Set G) = s := rfl

/-- Membership in the underlying `carrier`. -/
@[simp] theorem mem_carrier {A : NaryHyperideal G m n} {x : G} : x ∈ A.carrier ↔ x ∈ A := Iff.rfl

/-- Extensionality of hyperideals by membership. -/
@[ext] theorem ext {A B : NaryHyperideal G m n} (h : ∀ x : G, x ∈ A ↔ x ∈ B) : A = B :=
  SetLike.ext h

/-- A hyperideal contains `0`. -/
theorem zero_mem (A : NaryHyperideal G m n) : (0 : G) ∈ A := A.zero_mem'

/-- Nonemptiness of any hyperideal as a subset of `G`. -/
theorem nonempty (A : NaryHyperideal G m n) : (A : Set G).Nonempty := ⟨0, A.zero_mem⟩

/-- Closure of a hyperideal under negation. -/
theorem neg_mem {A : NaryHyperideal G m n} {x : G} (hx : x ∈ A) : -x ∈ A := A.neg_mem' hx

/-- Closure of a hyperideal under `m`-ary hyperaddition. -/
theorem haddN_mem {A : NaryHyperideal G m n} {v : Fin m → G} (hv : ∀ i, v i ∈ A) :
    NaryHyperAdd.haddN v ⊆ A := A.haddN_mem' hv

/-- Closure of a hyperideal under `n`-ary multiplication when one factor lies in `A`. -/
theorem nmul_mem {A : NaryHyperideal G m n} {v : Fin n → G} (hv : ∃ i, v i ∈ A) :
    NaryMul.nmul v ∈ A := A.nmul_mem' hv

/-- Closure of a hyperideal under `nmul` in a specific slot `i`. -/
theorem nmul_mem_at {A : NaryHyperideal G m n} {v : Fin n → G} (i : Fin n) (hi : v i ∈ A) :
    NaryMul.nmul v ∈ A := A.nmul_mem ⟨i, hi⟩

/-- Closure of a hyperideal under setwise `m`-ary hyperaddition `haddNSet`. -/
theorem haddNSet_subset {A : NaryHyperideal G m n} {S : Fin m → Set G} (hS : ∀ i, S i ⊆ A) :
    haddNSet S ⊆ A := fun _ ⟨_, hv, hzv⟩ ↦ A.haddN_mem (fun i ↦ hS i (hv i)) hzv

end SetLikeAPI

section HyperringMemAPI
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- Negation equivalence `-x ∈ A ↔ x ∈ A` in a hyperideal. -/
@[simp] theorem neg_mem_iff {A : NaryHyperideal G m n} {x : G} : -x ∈ A ↔ x ∈ A :=
  ⟨fun h ↦ CanonicalNaryHypergroup.neg_neg (m := m) x ▸ A.neg_mem h, A.neg_mem⟩

/-- Closure of a hyperideal under derived binary hyperaddition `haddN (pairPad 0 x y)`. -/
theorem haddN_pairPad_mem {A : NaryHyperideal G m n} {x y z : G} (hx : x ∈ A) (hy : y ∈ A)
    (hz : z ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 x y)) : z ∈ A := by
  refine A.haddN_mem (fun j ↦ ?_) hz
  simp only [NaryHyper.pairPad_apply]; split_ifs
  · exact hx
  · exact hy
  · exact A.zero_mem

/-- Closure of a hyperideal under derived binary multiplication on the left. -/
theorem nmulBin_mem_left {A : NaryHyperideal G m n} {x : G} (hx : x ∈ A) (y : G) :
    CommKrasnerMnHyperring.nmulBin (n := n) x y ∈ A := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  exact A.nmul_mem ⟨⟨0, by omega⟩, by simp [hx]⟩

/-- Closure of a hyperideal under derived binary multiplication on the right. -/
theorem nmulBin_mem_right {A : NaryHyperideal G m n} (x : G) {y : G} (hy : y ∈ A) :
    CommKrasnerMnHyperring.nmulBin (n := n) x y ∈ A := by
  rw [CommKrasnerMnHyperring.nmulBin_comm]
  exact nmulBin_mem_left hy x

/-- Closure of a hyperideal under positive binary powers `nmulPow x r` (`1 ≤ r`). -/
theorem nmulPow_mem {A : NaryHyperideal G m n} {x : G} (hx : x ∈ A) {r : ℕ} (hr : 1 ≤ r) :
    CommKrasnerMnHyperring.nmulPow (n := n) x r ∈ A := by
  rcases Nat.exists_eq_add_of_le' hr with ⟨k, rfl⟩
  rw [CommKrasnerMnHyperring.nmulPow_succ]
  exact nmulBin_mem_right _ hx

/-- Closure of a hyperideal under `iterNmul l v` whenever at least one coordinate lies in `A`. -/
theorem iterNmul_mem {A : NaryHyperideal G m n} {l : ℕ} {v : Fin (l * (n - 1) + 1) → G}
    (hv : ∃ i, v i ∈ A) : CommKrasnerMnHyperring.iterNmul (n := n) l v ∈ A := by
  rcases hv with ⟨i, hi⟩
  rw [← CommKrasnerMnHyperring.nmulFinset_univ_eq_iterNmul,
    CommKrasnerMnHyperring.nmulFinset_erase (Finset.mem_univ i)]
  exact nmulBin_mem_left hi _

/-- Decomposition of `NaryMul.nmul v` along any coordinate `i : Fin n` using `nmulBin`. -/
theorem nmul_eq_nmulBin_update (v : Fin n → G) (i : Fin n) :
    NaryMul.nmul v =
      CommKrasnerMnHyperring.nmulBin (n := n) (v i)
        (NaryMul.nmul (Function.update v i 1)) := by
  rw [← CommKrasnerMnHyperring.nmulFinset_univ_eq_nmul,
    ← CommKrasnerMnHyperring.nmulFinset_univ_eq_nmul,
    CommKrasnerMnHyperring.nmulFinset_erase (Finset.mem_univ i),
    CommKrasnerMnHyperring.nmulFinset_erase (Finset.mem_univ i),
    Function.update_self, CommKrasnerMnHyperring.one_nmulBin]
  congr 1
  exact CommKrasnerMnHyperring.nmulFinset_congr rfl fun j hj ↦
    (Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _).symm

/-- Every `haddN u` equals the `haddList` hypersum in
`CommKrasnerMnHyperring.toCommKrasnerHyperring`. -/
theorem haddN_eq_haddList (u : Fin m → G) :
    NaryHyperAdd.haddN u =
      @haddList G (CommKrasnerMnHyperring.toCommKrasnerHyperring G m n).toHyperAdd _
        (List.ofFn u) :=
  haddN_eq_haddList_local m le_rfl u fun j hj ↦ absurd j.isLt (by omega)

/-- Smart constructor building a `NaryHyperideal` from a subset closed under `0`, `-`, binary
hyperaddition `haddN (pairPad 0 x y)`, and `nmulBin r x`. -/
@[expose] def ofBinary (s : Set G) (hz : (0 : G) ∈ s) (hneg : ∀ {x : G}, x ∈ s → -x ∈ s)
    (hadd : ∀ {x y : G}, x ∈ s → y ∈ s →
      NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 x y) ⊆ s)
    (hmul : ∀ (r : G) {x : G}, x ∈ s → CommKrasnerMnHyperring.nmulBin (n := n) r x ∈ s) :
    NaryHyperideal G m n where
  carrier := s
  zero_mem' := hz
  neg_mem' := hneg
  haddN_mem' := fun {v} hv z hz' ↦ by
    rw [haddN_eq_haddList] at hz'
    let _inst := CommKrasnerMnHyperring.toCommKrasnerHyperring G m n
    suffices hlist : ∀ l : List G, (∀ a ∈ l, a ∈ s) → haddList l ⊆ s from
      hlist (List.ofFn v) (fun a ha ↦ by
        rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩; exact hv i) hz'
    intro l hl
    induction l with
    | nil => rwa [haddList_nil, Set.singleton_subset_iff]
    | cons a l ih =>
      rw [Polygroup.haddList_cons]
      intro w hw
      rcases mem_haddLeft_iff.mp hw with ⟨b, hb, hwb⟩
      have ha : a ∈ s := hl a (by simp)
      have hbs : b ∈ s := ih (fun x hx ↦ hl x (by simp [hx])) hb
      exact hadd ha hbs hwb
  nmul_mem' := fun {v} ⟨i, hi⟩ ↦ by
    rw [nmul_eq_nmulBin_update v i, CommKrasnerMnHyperring.nmulBin_comm]
    exact hmul _ hi

/-- Membership characterization for `NaryHyperideal.ofBinary`. -/
@[simp] theorem mem_ofBinary {s : Set G} {hz} {hneg} {hadd} {hmul} {x : G} :
    x ∈ ofBinary (m := m) (n := n) s hz hneg hadd hmul ↔ x ∈ s := Iff.rfl

/-- Every hyperideal forms an `m`-ary subhypergroup of `(G, haddN)` (reversibility inside `A`). -/
theorem isSubhypergroup (A : NaryHyperideal G m n) {v : Fin m → G} (hv : ∀ j, v j ∈ A)
    (i : Fin m) {a : G} (ha : a ∈ A) :
    ∃ x ∈ A, a ∈ NaryHyperAdd.haddN (Function.update v i x) := by
  let w : Fin m → G := Function.update (fun j ↦ -v j) i a
  have hw : ∀ j, w j ∈ A := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp [w, ha]
    · simp [w, Function.update_of_ne hji, A.neg_mem (hv j)]
  obtain ⟨x, hx⟩ := CanonicalNaryHypergroup.haddN_nonempty w
  have hxA : x ∈ A := A.haddN_mem hw hx
  refine ⟨x, hxA, ?_⟩
  have hrev := CanonicalNaryHypergroup.mem_haddN_rev hx i
  let e : Equiv.Perm (Fin m) :=
    { toFun := fun k ↦
        if hk0 : k.val = 0 then i
        else if hki : k.val ≤ i.val then ⟨k.val - 1, by have := i.isLt; omega⟩
        else k
      invFun := fun k ↦
        if hki : k = i then ⟨0, by have := i.isLt; omega⟩
        else if hklt : k.val < i.val then ⟨k.val + 1, by have := i.isLt; omega⟩
        else k
      left_inv := fun k ↦ by
        have hi := i.isLt; have hk := k.isLt; dsimp only
        by_cases hk0 : k.val = 0
        · simp [hk0, Fin.ext_iff]
        · by_cases hki : k.val ≤ i.val
          · have hne : (⟨k.val - 1, by omega⟩ : Fin m) ≠ i := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            have hlt : (⟨k.val - 1, by omega⟩ : Fin m).val < i.val := by dsimp; omega
            simp only [hk0, ↓reduceDIte, hki, hne, hlt]
            exact Fin.ext (by dsimp; omega)
          · have hne : k ≠ i := fun h ↦ hki (h ▸ le_rfl)
            have hnlt : ¬ k.val < i.val := by omega
            simp only [hk0, ↓reduceDIte, hki, hne, hnlt]
      right_inv := fun k ↦ by
        have hi := i.isLt; have hk := k.isLt; dsimp only
        by_cases hki : k = i
        · simp [hki]
        · have hval : k.val ≠ i.val := fun h ↦ hki (Fin.ext h)
          by_cases hklt : k.val < i.val
          · have hne0 : (⟨k.val + 1, by omega⟩ : Fin m).val ≠ 0 := by dsimp; omega
            have hle : (⟨k.val + 1, by omega⟩ : Fin m).val ≤ i.val := by dsimp; omega
            simp only [hki, ↓reduceDIte, hklt, hne0, hle]
            exact Fin.ext (by dsimp)
          · have hne0 : k.val ≠ 0 := by omega
            have hnle : ¬ k.val ≤ i.val := by omega
            simp only [hki, ↓reduceDIte, hklt, hne0, hnle] }
  have hvec : NaryHyper.revVec i x (fun j ↦ -w j) = Function.update v i x ∘ ⇑e := by
    ext k; have hk := k.isLt; have hi := i.isLt
    simp only [NaryHyper.revVec_apply, Function.comp_apply, e, Equiv.coe_fn_mk]
    by_cases hk0 : k.val = 0
    · simp [hk0]
    · by_cases hki : k.val ≤ i.val
      · have hne : (⟨k.val - 1, by omega⟩ : Fin m) ≠ i := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [hk0, hki, w, Function.update_of_ne hne, CanonicalNaryHypergroup.neg_neg]
      · have hne : k ≠ i := fun h ↦ hki (h ▸ le_rfl)
        simp [hk0, hki, w, Function.update_of_ne hne, CanonicalNaryHypergroup.neg_neg]
  have hwi : w i = a := Function.update_self i a (fun j ↦ -v j)
  rwa [hwi, hvec, CanonicalNaryHypergroup.haddN_perm] at hrev

/-- Smart constructor building a `NaryHyperideal` from any nonempty `m`-ary subhypergroup closed
under `nmul` absorption in every slot. -/
@[expose] def ofSubhypergroup (s : Set G) (hne : s.Nonempty)
    (hadd : ∀ {v : Fin m → G}, (∀ i, v i ∈ s) → NaryHyperAdd.haddN v ⊆ s)
    (hquasi : ∀ (v : Fin m → G), (∀ j, v j ∈ s) → ∀ (i : Fin m) (a : G), a ∈ s →
      ∃ x ∈ s, a ∈ NaryHyperAdd.haddN (Function.update v i x))
    (hnmul : ∀ {v : Fin n → G}, (∃ i, v i ∈ s) → NaryMul.nmul v ∈ s) :
    NaryHyperideal G m n :=
  have hz : (0 : G) ∈ s := by
    obtain ⟨a₀, ha₀⟩ := hne
    have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
    have h0 : NaryMul.nmul (NaryHyper.pairPad (n := n) 0 a₀ 0) = 0 :=
      NaryMonoidWithZero.nmul_eq_zero_of_eq_zero (i := ⟨1, by omega⟩) (by simp)
    rw [← h0]
    exact hnmul ⟨⟨0, by omega⟩, by simpa using ha₀⟩
  { carrier := s
    zero_mem' := hz
    neg_mem' := fun {a} ha ↦ by
      have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le_m (G := G) (m := m)
      have hpad : ∀ j : Fin m, NaryHyper.singlePad (n := m) 0 a j ∈ s := fun j ↦ by
        simp only [NaryHyper.singlePad_apply]; split_ifs
        · exact ha
        · exact hz
      obtain ⟨x, hx, h0x⟩ := hquasi (NaryHyper.singlePad (n := m) 0 a) hpad ⟨1, by omega⟩ 0 hz
      rw [← NaryHyper.pairPad_eq_update_singlePad hm,
        CanonicalNaryHypergroup.zero_mem_haddN_pairPad_iff] at h0x
      rwa [← h0x]
    haddN_mem' := hadd
    nmul_mem' := hnmul }

/-- Membership characterization for `NaryHyperideal.ofSubhypergroup`. -/
@[simp] theorem mem_ofSubhypergroup {s : Set G} {hne} {hadd} {hquasi} {hnmul} {x : G} :
    x ∈ ofSubhypergroup (m := m) (n := n) s hne hadd hquasi hnmul ↔ x ∈ s := Iff.rfl

/-- A subset `s ⊆ G` is the carrier of a `NaryHyperideal` if and only if it is a nonempty `m`-ary
subhypergroup absorbing `n`-ary multiplication. -/
theorem exists_hyperideal_eq_iff_subhypergroup (s : Set G) :
    (∃ A : NaryHyperideal G m n, (A : Set G) = s) ↔
      s.Nonempty ∧
      (∀ v : Fin m → G, (∀ i, v i ∈ s) → NaryHyperAdd.haddN v ⊆ s) ∧
      (∀ (v : Fin m → G), (∀ j, v j ∈ s) → ∀ (i : Fin m) (a : G), a ∈ s →
        ∃ x ∈ s, a ∈ NaryHyperAdd.haddN (Function.update v i x)) ∧
      (∀ v : Fin n → G, (∃ i, v i ∈ s) → NaryMul.nmul v ∈ s) := by
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨A.nonempty, fun v hv ↦ A.haddN_mem hv, fun v hv i a ha ↦ A.isSubhypergroup hv i ha,
      fun v hv ↦ A.nmul_mem hv⟩
  · rintro ⟨hne, hadd, hquasi, hnmul⟩
    exact ⟨ofSubhypergroup s hne (fun {v} hv ↦ hadd v hv) hquasi (fun {v} hv ↦ hnmul v hv), rfl⟩

end HyperringMemAPI

section Lattice
variable {G : Type*} {m n : ℕ}

section OrderAndInf
variable [CanonicalNaryHypergroup G m] [NaryMul G n]

/-- Partial order on `NaryHyperideal G m n` induced by subset inclusion. -/
instance instPartialOrder : PartialOrder (NaryHyperideal G m n) :=
  .ofSetLike (NaryHyperideal G m n)

/-- Order characterization for hyperideals (`A ≤ B ↔ (A : Set G) ⊆ B`). -/
theorem le_def {A B : NaryHyperideal G m n} : A ≤ B ↔ ∀ ⦃x : G⦄, x ∈ A → x ∈ B := Iff.rfl

/-- Top hyperideal `⊤` given by the whole ambient hyperring `Set.univ`. -/
instance instTop : Top (NaryHyperideal G m n) where
  top :=
    { carrier := Set.univ
      zero_mem' := Set.mem_univ _
      neg_mem' := fun _ ↦ Set.mem_univ _
      haddN_mem' := fun _ ↦ Set.subset_univ _
      nmul_mem' := fun _ ↦ Set.mem_univ _ }

/-- Underlying set of the top hyperideal `⊤`. -/
@[simp] theorem coe_top : ((⊤ : NaryHyperideal G m n) : Set G) = Set.univ := rfl

/-- Every element of `G` belongs to `⊤`. -/
@[simp] theorem mem_top (x : G) : x ∈ (⊤ : NaryHyperideal G m n) := Set.mem_univ x

/-- Every hyperideal is contained in `⊤`. -/
@[simp] theorem le_top (A : NaryHyperideal G m n) : A ≤ ⊤ := fun _ _ ↦ Set.mem_univ _

/-- Binary meet `A ⊓ B` of two hyperideals given by set intersection. -/
instance instInf : Min (NaryHyperideal G m n) where
  min A B :=
    { carrier := (A : Set G) ∩ B
      zero_mem' := ⟨A.zero_mem, B.zero_mem⟩
      neg_mem' := fun hx ↦ ⟨A.neg_mem hx.1, B.neg_mem hx.2⟩
      haddN_mem' := fun hv ↦
        Set.subset_inter (A.haddN_mem fun i ↦ (hv i).1) (B.haddN_mem fun i ↦ (hv i).2)
      nmul_mem' := fun ⟨i, hi⟩ ↦ ⟨A.nmul_mem ⟨i, hi.1⟩, B.nmul_mem ⟨i, hi.2⟩⟩ }

/-- Underlying set of the meet `A ⊓ B` of two hyperideals. -/
@[simp] theorem coe_inf (A B : NaryHyperideal G m n) :
    ((A ⊓ B : NaryHyperideal G m n) : Set G) = (A : Set G) ∩ B := rfl

/-- Membership characterization for `A ⊓ B`. -/
@[simp] theorem mem_inf {A B : NaryHyperideal G m n} {x : G} : x ∈ A ⊓ B ↔ x ∈ A ∧ x ∈ B := Iff.rfl

/-- Arbitrary infimum `sInf S` of a family of hyperideals given by intersection. -/
instance instInfSet : InfSet (NaryHyperideal G m n) where
  sInf S :=
    { carrier := ⋂ A ∈ S, (A : Set G)
      zero_mem' := Set.mem_iInter₂.mpr fun A _ ↦ A.zero_mem
      neg_mem' := fun hx ↦ Set.mem_iInter₂.mpr fun A hA ↦ A.neg_mem (Set.mem_iInter₂.mp hx A hA)
      haddN_mem' := fun hv _ hzv ↦
        Set.mem_iInter₂.mpr fun A hA ↦ A.haddN_mem (fun i ↦ Set.mem_iInter₂.mp (hv i) A hA) hzv
      nmul_mem' := fun ⟨i, hi⟩ ↦
        Set.mem_iInter₂.mpr fun A hA ↦ A.nmul_mem ⟨i, Set.mem_iInter₂.mp hi A hA⟩ }

/-- Underlying set of the infimum `sInf S` of a family of hyperideals. -/
@[simp] theorem coe_sInf (S : Set (NaryHyperideal G m n)) :
    ((sInf S : NaryHyperideal G m n) : Set G) = ⋂ A ∈ S, (A : Set G) := rfl

/-- Membership characterization for `sInf S`. -/
@[simp] theorem mem_sInf {S : Set (NaryHyperideal G m n)} {x : G} :
    x ∈ sInf S ↔ ∀ A ∈ S, x ∈ A := Set.mem_iInter₂

/-- Membership characterization for `iInf f`. -/
@[simp] theorem mem_iInf {ι : Sort*} {f : ι → NaryHyperideal G m n} {x : G} :
    x ∈ ⨅ i, f i ↔ ∀ i, x ∈ f i := by
  change x ∈ sInf (Set.range f) ↔ _
  simp [mem_sInf]

end OrderAndInf

section CompleteLatticeInst
variable [CommKrasnerMnHyperring G m n]

/-- Bottom hyperideal `⊥` given by the zero singleton `{0}`. -/
instance instBot : Bot (NaryHyperideal G m n) where
  bot :=
    { carrier := {0}
      zero_mem' := rfl
      neg_mem' := fun hx ↦ by
        rw [Set.mem_singleton_iff] at hx ⊢
        rw [hx, CanonicalNaryHypergroup.neg_zero]
      haddN_mem' := fun {v} hv z hz ↦ by
        have hv0 : v = NaryHyper.singlePad (n := m) 0 0 := by
          ext i; simp only [NaryHyper.singlePad_apply]; split_ifs <;> exact hv i
        rwa [hv0, CanonicalNaryHypergroup.haddN_zero] at hz
      nmul_mem' := fun ⟨i, hi⟩ ↦ NaryMonoidWithZero.nmul_eq_zero_of_eq_zero hi }

/-- Underlying set of the zero hyperideal `⊥`. -/
@[simp] theorem coe_bot : ((⊥ : NaryHyperideal G m n) : Set G) = {0} := rfl

/-- Membership characterization for the zero hyperideal `⊥`. -/
@[simp] theorem mem_bot {x : G} : x ∈ (⊥ : NaryHyperideal G m n) ↔ x = 0 := Set.mem_singleton_iff

/-- Every hyperideal contains `⊥`. -/
theorem bot_le (A : NaryHyperideal G m n) : ⊥ ≤ A := fun x hx ↦ by
  rw [mem_bot.mp hx]; exact A.zero_mem

/-- `NaryHyperideal G m n` forms a complete lattice ordered by inclusion. -/
noncomputable instance instCompleteLattice : CompleteLattice (NaryHyperideal G m n) :=
  { completeLatticeOfInf (NaryHyperideal G m n) fun _ ↦
      ⟨fun _ hA _ hx ↦ mem_sInf.mp hx _ hA, fun _ hB _ hx ↦ mem_sInf.mpr fun _ hA ↦ hB hA hx⟩ with
    bot := ⊥
    bot_le := bot_le
    top := ⊤
    le_top := le_top
    inf := (· ⊓ ·)
    le_inf := fun _ _ _ h1 h2 _ hx ↦ ⟨h1 hx, h2 hx⟩
    inf_le_left := fun _ _ _ hx ↦ hx.1
    inf_le_right := fun _ _ _ hx ↦ hx.2 }

/-- A hyperideal equals `⊤` if and only if it contains `1`. -/
theorem eq_top_iff_one_mem {A : NaryHyperideal G m n} : A = ⊤ ↔ (1 : G) ∈ A :=
  ⟨fun h ↦ h ▸ mem_top 1, fun h1 ↦ le_antisymm (le_top A) fun x _ ↦ by
    rw [← CommKrasnerMnHyperring.nmulBin_one (n := n) x]
    exact nmulBin_mem_right x h1⟩

/-- A hyperideal is proper (`A ≠ ⊤`) if and only if `1 ∉ A`. -/
theorem ne_top_iff_one_notMem {A : NaryHyperideal G m n} : A ≠ ⊤ ↔ (1 : G) ∉ A :=
  eq_top_iff_one_mem.not

/-- The zero hyperideal `⊥` is proper if and only if `G` is nontrivial. -/
theorem bot_ne_top_iff_nontrivial : (⊥ : NaryHyperideal G m n) ≠ ⊤ ↔ Nontrivial G := by
  rw [ne_top_iff_one_notMem, mem_bot, nontrivial_iff_exists_ne (0 : G)]
  refine ⟨fun h1 ↦ ⟨1, h1⟩, fun ⟨x, hx⟩ h01 ↦ ?_⟩
  have hx0 : x = 0 := by
    rw [← CommKrasnerMnHyperring.nmulBin_one (n := n) x, h01,
      CommKrasnerMnHyperring.nmulBin_zero]
  exact hx hx0

/-- Hyperideal generated by a subset `s ⊆ G`. -/
@[expose] def span (s : Set G) : NaryHyperideal G m n := sInf {A : NaryHyperideal G m n | s ⊆ A}

/-- Definitional unfolding of `NaryHyperideal.span`. -/
lemma span_def (s : Set G) :
    span (G := G) (m := m) (n := n) s = sInf {A : NaryHyperideal G m n | s ⊆ A} := rfl

/-- Generators belong to `span s`. -/
theorem subset_span {s : Set G} : s ⊆ span (G := G) (m := m) (n := n) s := fun _ hx ↦
  mem_sInf.mpr fun _ hA ↦ hA hx

/-- `span s ≤ A` if and only if `s ⊆ A`. -/
@[simp] theorem span_le {s : Set G} {A : NaryHyperideal G m n} :
    span (G := G) (m := m) (n := n) s ≤ A ↔ s ⊆ A :=
  ⟨fun h ↦ subset_span.trans h, fun h _ hx ↦ mem_sInf.mp hx A h⟩

end CompleteLatticeInst
end Lattice

/-- Galois insertion between `Set G` and `NaryHyperideal G m n`. -/
noncomputable def gi (G : Type*) (m n : ℕ) [CommKrasnerMnHyperring G m n] :
    GaloisInsertion (span (G := G) (m := m) (n := n)) SetLike.coe where
  choice s _ := span s
  gc _ _ := span_le
  le_l_u _ := subset_span
  choice_eq _ _ := rfl

section SpanAndSup
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- `span` is monotone. -/
theorem span_mono {s t : Set G} (h : s ⊆ t) :
    span (G := G) (m := m) (n := n) s ≤ span t :=
  span_le.mpr (h.trans subset_span)

/-- `span (A : Set G) = A` for any hyperideal `A`. -/
@[simp] theorem span_eq (A : NaryHyperideal G m n) : span (G := G) (m := m) (n := n) A = A :=
  le_antisymm (span_le.mpr Set.Subset.rfl) subset_span

/-- Principal hyperideal `⟨a⟩` generated by an element `a : G`. -/
@[expose] def spanSingleton (a : G) : NaryHyperideal G m n where
  carrier := {z | ∃ r : G, CommKrasnerMnHyperring.nmulBin (n := n) r a = z}
  zero_mem' := ⟨0, CommKrasnerMnHyperring.zero_nmulBin a⟩
  neg_mem' := fun ⟨r, hr⟩ ↦ ⟨-r, by rw [CommKrasnerMnHyperring.neg_nmulBin, hr]⟩
  haddN_mem' := fun {v} hv z hz ↦ by
    choose r hr using hv
    have hv_eq : v = fun j ↦ CommKrasnerMnHyperring.nmulBin (n := n) (r j) a :=
      funext fun j ↦ (hr j).symm
    rw [hv_eq, ← CommKrasnerMnHyperring.haddN_nmulBin r a] at hz
    rcases hz with ⟨s, _, rfl⟩
    exact ⟨s, rfl⟩
  nmul_mem' := fun {v} ⟨i, r, hr⟩ ↦ by
    rw [nmul_eq_nmulBin_update v i, ← hr, CommKrasnerMnHyperring.nmulBin_comm,
      ← CommKrasnerMnHyperring.nmulBin_assoc]
    exact ⟨_, rfl⟩

/-- Membership characterization for the principal hyperideal `spanSingleton a`. -/
@[simp] theorem mem_spanSingleton {a z : G} :
    z ∈ spanSingleton (m := m) (n := n) a ↔
      ∃ r : G, CommKrasnerMnHyperring.nmulBin (n := n) r a = z := Iff.rfl

/-- `a` belongs to `spanSingleton a`. -/
theorem mem_spanSingleton_self (a : G) : a ∈ spanSingleton (m := m) (n := n) a :=
  ⟨1, CommKrasnerMnHyperring.one_nmulBin a⟩

/-- `spanSingleton a ≤ A` if and only if `a ∈ A`. -/
@[simp] theorem spanSingleton_le_iff {a : G} {A : NaryHyperideal G m n} :
    spanSingleton (m := m) (n := n) a ≤ A ↔ a ∈ A :=
  ⟨fun h ↦ h (mem_spanSingleton_self a), fun ha _ ⟨r, hr⟩ ↦ hr ▸ nmulBin_mem_right r ha⟩

/-- The hyperideal `span {a}` coincides with `spanSingleton a`. -/
@[simp] theorem span_singleton (a : G) :
    span (G := G) (m := m) (n := n) {a} = spanSingleton a :=
  le_antisymm (span_le.mpr (Set.singleton_subset_iff.mpr (mem_spanSingleton_self a)))
    (spanSingleton_le_iff.mpr (subset_span rfl))

private def supCarrier (A B : NaryHyperideal G m n) : Set G :=
  {z | ∃ a ∈ A, ∃ b ∈ B, z ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 a b)}

private def binSup (A B : NaryHyperideal G m n) : NaryHyperideal G m n :=
  ofBinary (supCarrier A B)
    ⟨0, A.zero_mem, 0, B.zero_mem, by
      rw [NaryHyper.pairPad_right_eq, CanonicalNaryHypergroup.haddN_zero]
      exact Set.mem_singleton _⟩
    (fun ⟨a, ha, b, hb, hz⟩ ↦ ⟨-a, A.neg_mem ha, -b, B.neg_mem hb, by
      have hneg := CanonicalNaryHypergroup.image_neg_haddN (NaryHyper.pairPad (n := m) 0 a b)
      have hpad : (fun j ↦ -(NaryHyper.pairPad (n := m) 0 a b j)) =
          NaryHyper.pairPad (n := m) 0 (-a) (-b) := by
        ext j; simp only [NaryHyper.pairPad_apply]; split_ifs <;> simp
      rw [hpad] at hneg
      exact hneg ▸ ⟨_, hz, rfl⟩⟩)
    (fun {x y} ⟨a₁, ha₁, b₁, hb₁, hx⟩ ⟨a₂, ha₂, b₂, hb₂, hy⟩ z hz ↦ by
      let _inst := CommKrasnerMnHyperring.toCommKrasnerHyperring G m n
      have hx' : x ∈ HyperAdd.hadd a₁ b₁ := hx
      have hy' : y ∈ HyperAdd.hadd a₂ b₂ := hy
      have hz' : z ∈ haddList [x, y] := by
        rw [Polygroup.haddList_cons, haddList_singleton, haddLeft_singleton]; exact hz
      have hsub := mem_haddList_haddSet [a₁, a₂] [b₁, b₂] rfl [x, y] rfl fun i hi ↦ by
        rcases i with _ | _ | i
        · simpa using hx'
        · simpa using hy'
        · simp only [List.length_cons, List.length_nil] at hi; omega
      rcases mem_haddSet_iff.mp (hsub hz') with ⟨a, ha, b, hb, hzab⟩
      have haA : a ∈ A := by
        have : haddList [a₁, a₂] = HyperAdd.hadd a₁ a₂ := by
          rw [Polygroup.haddList_cons, haddList_singleton, haddLeft_singleton]
        rw [this] at ha
        exact A.haddN_pairPad_mem ha₁ ha₂ ha
      have hbB : b ∈ B := by
        have : haddList [b₁, b₂] = HyperAdd.hadd b₁ b₂ := by
          rw [Polygroup.haddList_cons, haddList_singleton, haddLeft_singleton]
        rw [this] at hb
        exact B.haddN_pairPad_mem hb₁ hb₂ hb
      exact ⟨a, haA, b, hbB, hzab⟩)
    (fun r {x} ⟨a, ha, b, hb, hx⟩ ↦ ⟨CommKrasnerMnHyperring.nmulBin (n := n) r a,
      nmulBin_mem_right r ha, CommKrasnerMnHyperring.nmulBin (n := n) r b,
      nmulBin_mem_right r hb, by
        have himg := CommKrasnerMnHyperring.nmulBin_haddN (n := n) r
          (NaryHyper.pairPad (n := m) 0 a b)
        have hpad : (fun j ↦ CommKrasnerMnHyperring.nmulBin (n := n) r
            (NaryHyper.pairPad (n := m) 0 a b j)) =
            NaryHyper.pairPad (n := m) 0 (CommKrasnerMnHyperring.nmulBin (n := n) r a)
              (CommKrasnerMnHyperring.nmulBin (n := n) r b) := by
          ext j; simp only [NaryHyper.pairPad_apply]; split_ifs <;> simp
        rw [hpad] at himg
        exact himg ▸ ⟨x, hx, rfl⟩⟩)

/-- Membership characterization for the binary join `A ⊔ B` of two hyperideals. -/
theorem mem_sup_iff {A B : NaryHyperideal G m n} {z : G} :
    z ∈ A ⊔ B ↔
      ∃ a ∈ A, ∃ b ∈ B, z ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 a b) := by
  have hsup : A ⊔ B = binSup A B := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · intro x hx
      refine ⟨x, hx, 0, B.zero_mem, ?_⟩
      rw [NaryHyper.pairPad_right_eq, CanonicalNaryHypergroup.haddN_zero]
      exact Set.mem_singleton x
    · intro y hy
      refine ⟨0, A.zero_mem, y, hy, ?_⟩
      have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le_m (G := G) (m := m)
      have hupd : NaryHyper.pairPad (n := m) 0 0 y =
          Function.update (fun _ ↦ (0 : G)) ⟨1, by omega⟩ y := by
        ext j; rcases j with ⟨_ | _ | j, _⟩ <;> simp
      rw [hupd, CanonicalNaryHypergroup.haddN_zero_at]
      exact Set.mem_singleton y
    · rintro z ⟨a, ha, b, hb, hzab⟩
      exact haddN_pairPad_mem (le_def.mp le_sup_left ha) (le_def.mp le_sup_right hb) hzab
  rw [hsup]
  exact mem_ofBinary

/-- Membership characterization for the supremum of a nonempty directed family of hyperideals. -/
theorem mem_sSup_of_directedOn {C : Set (NaryHyperideal G m n)} (hne : C.Nonempty)
    (hdir : DirectedOn (· ≤ ·) C) {x : G} : x ∈ sSup C ↔ ∃ A ∈ C, x ∈ A := by
  let U : NaryHyperideal G m n :=
    { carrier := ⋃ A ∈ C, (A : Set G)
      zero_mem' := by
        obtain ⟨A₀, hA₀⟩ := hne
        exact Set.mem_iUnion₂.mpr ⟨A₀, hA₀, A₀.zero_mem⟩
      neg_mem' := fun {y} hy ↦ by
        rcases Set.mem_iUnion₂.mp hy with ⟨A, hA, hyA⟩
        exact Set.mem_iUnion₂.mpr ⟨A, hA, A.neg_mem hyA⟩
      haddN_mem' := fun {v} hv z hz ↦ by
        choose A hAC hvA using fun i ↦ Set.mem_iUnion₂.mp (hv i)
        have hupper : ∀ s : Finset (Fin m), ∃ D ∈ C, ∀ i ∈ s, A i ≤ D := fun s ↦ by
          classical
          induction s using Finset.induction with
          | empty => obtain ⟨A₀, hA₀⟩ := hne; exact ⟨A₀, hA₀, fun _ h ↦ by simp at h⟩
          | insert i s _ ih =>
            obtain ⟨D₀, hD₀, hs⟩ := ih
            obtain ⟨D, hDC, hAD, hDD⟩ := hdir (A i) (hAC i) D₀ hD₀
            exact ⟨D, hDC, fun j hj ↦ by
              rcases Finset.mem_insert.mp hj with rfl | hjs
              · exact hAD
              · exact (hs j hjs).trans hDD⟩
        obtain ⟨D, hDC, hle⟩ := hupper Finset.univ
        exact Set.mem_iUnion₂.mpr
          ⟨D, hDC, D.haddN_mem (fun i ↦ hle i (Finset.mem_univ i) (hvA i)) hz⟩
      nmul_mem' := fun {v} ⟨i, hi⟩ ↦ by
        rcases Set.mem_iUnion₂.mp hi with ⟨A, hA, hvA⟩
        exact Set.mem_iUnion₂.mpr ⟨A, hA, A.nmul_mem ⟨i, hvA⟩⟩ }
  have hsSup : sSup C = U := le_antisymm
    (sSup_le fun A hA y hy ↦ Set.mem_iUnion₂.mpr ⟨A, hA, hy⟩)
    (fun y hy ↦ by
      rcases Set.mem_iUnion₂.mp hy with ⟨A, hA, hyA⟩
      exact le_sSup hA hyA)
  constructor
  · intro hx
    rw [hsSup] at hx
    rcases Set.mem_iUnion₂.mp hx with ⟨A, hAC, hxA⟩
    exact ⟨A, hAC, hxA⟩
  · rintro ⟨A, hAC, hxA⟩
    exact le_sSup hAC hxA

end SpanAndSup
end NaryHyperideal

section HyperidealAndHomFinset
variable {G G₁ G₂ : Type*} {m n : ℕ}

/-- A hyperideal absorbs `nmulFinset I x` whenever at least one index `a ∈ I` satisfies
`x a ∈ A`. -/
theorem CommKrasnerMnHyperring.nmulFinset_mem_of_mem [CommKrasnerMnHyperring G m n] {ι : Type*}
    {I : Finset ι} {A : NaryHyperideal G m n} {x : ι → G} {a : ι} (ha : a ∈ I) (hxa : x a ∈ A) :
    CommKrasnerMnHyperring.nmulFinset (n := n) I x ∈ A := by
  classical
  rw [CommKrasnerMnHyperring.nmulFinset_erase ha]
  exact NaryHyperideal.nmulBin_mem_left hxa _

/-- Distributivity of `nmulFinset I` over `m`-ary hyperaddition `haddN` in slot `i ∈ I`. -/
theorem CommKrasnerMnHyperring.nmulFinset_haddN [CommKrasnerMnHyperring G m n] {ι : Type*}
    [DecidableEq ι] {I : Finset ι} {i : ι} (hi : i ∈ I) (x : ι → G) (u : Fin m → G) :
    (fun y ↦ CommKrasnerMnHyperring.nmulFinset (n := n) I (Function.update x i y)) ''
        NaryHyperAdd.haddN u =
      NaryHyperAdd.haddN fun j ↦
        CommKrasnerMnHyperring.nmulFinset (n := n) I (Function.update x i (u j)) := by
  have hfun : ∀ y : G, CommKrasnerMnHyperring.nmulFinset (n := n) I (Function.update x i y) =
      CommKrasnerMnHyperring.nmulBin (n := n) y
        (CommKrasnerMnHyperring.nmulFinset (n := n) (I.erase i) x) := fun y ↦ by
    rw [CommKrasnerMnHyperring.nmulFinset_erase hi, Function.update_self]
    congr 1
    exact CommKrasnerMnHyperring.nmulFinset_congr rfl fun j hj ↦
      Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  simp_rw [hfun]
  exact CommKrasnerMnHyperring.haddN_nmulBin u _

/-- Any `KrasnerMnHom` preserves `nmulFinset`. -/
theorem KrasnerMnHom.map_nmulFinset
    [Zero G₁] [NaryMonoidWithZero G₁ n] [CommNarySemigroup G₁ n]
    [Zero G₂] [NaryMonoidWithZero G₂ n] [CommNarySemigroup G₂ n]
    [NaryHyperAdd G₁ m] [NaryHyperAdd G₂ m]
    (ψ : KrasnerMnHom G₁ G₂ m n) {ι : Type*} (I : Finset ι) (x : ι → G₁) :
    ψ (CommKrasnerMnHyperring.nmulFinset (n := n) I x) =
      CommKrasnerMnHyperring.nmulFinset (n := n) I (ψ ∘ x) := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a I ha ih =>
    rw [CommKrasnerMnHyperring.nmulFinset_insert ha, ψ.map_nmulBin, ih,
      CommKrasnerMnHyperring.nmulFinset_insert ha]
    rfl

end HyperidealAndHomFinset
end NaryHyper

end
