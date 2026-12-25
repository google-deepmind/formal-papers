module

public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Boolean Matrix Reachability and Sink-SCC Helpers

This module provides indexed Boolean mask and square Boolean matrix primitives (`idxList`, `bitGet`,
`mkMask`, `matGet`, `mkMat`) together with polynomial-time transitive closure (`transClose`),
characterization via `Relation.ReflTransGen` (`matGet_transClose_iff`), equivalence-class
coarsening cardinality bounds (`eqClasses_card_lt_of_strict_coarsen`), decreasing mask fixed points
(`decreasing_mask_fixed`), and existence of vertices in sink strongly connected components
(`exists_sink_of_nonempty`).

## Main definitions

* `PaperLib.CSP.idxList`: index list `0, 1, ..., vs.length - 1` built via `List.zipIdx`.
* `PaperLib.CSP.bitGet`, `PaperLib.CSP.mkMask`: indexed Boolean masks on `0, ..., m - 1`.
* `PaperLib.CSP.matGet`, `PaperLib.CSP.mkMat`: square `m × m` Boolean matrices (`List (List Bool)`).
* `PaperLib.CSP.tcStep`, `PaperLib.CSP.transClose`: iterative transitive closure in `m` steps.
* `PaperLib.CSP.MatReach`: reflexive-transitive reachability relation on `0, ..., m - 1`.
* `PaperLib.CSP.eqClasses`: equivalence classes of a Boolean equivalence matrix on `Fin m`.

## Main results

* `PaperLib.CSP.matGet_transClose_iff`: exact reachability characterization of `transClose`.
* `PaperLib.CSP.eqClasses_card_lt_of_strict_coarsen`: strict coarsening decreases class count.
* `PaperLib.CSP.decreasing_mask_fixed`: decreasing mask endomorphisms stabilize in `m` steps.
* `PaperLib.CSP.exists_sink_of_nonempty`: every finite nonempty directed graph has a sink-SCC node.
* `PaperLib.CSP.computableInPolyTime_transClose`, `PaperLib.CSP.computableInPolyTime_bitsAnyId`:
  polynomial-time computability of `transClose` and bit-mask existential checks.

## References

* T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms*,
  4th ed., MIT Press, 2022, Chapters 20 and 23.
-/

public section

namespace PaperLib.CSP

open _root_.Computability PaperLib.Computability PaperLib.Computability.PolyCombinators

/-- Canonical LSB-first binary embedding of natural numbers. -/
def encNatBits : ℕ ↪ List Bool where
  toFun := encodeBinaryNat
  inj' a b h := by
    simpa [evalBits_encodeBinaryNat] using congrArg evalBits h

/-- Polynomial upper bound `f x ≤ p.eval (s x)` for polynomial-time loop state sizes. -/
@[expose] def PolyBounded {α : Type*} (s f : α → ℕ) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x, f x ≤ p.eval (s x)

section IndexedMasksAndMatrices

/-- Index list `[0, 1, ..., vs.length - 1]` extracted from `vs.zipIdx` for unary-encoded loops. -/
@[expose] def idxList (vs : List ℕ) : List ℕ :=
  vs.zipIdx.map Prod.snd

@[simp] theorem length_idxList (vs : List ℕ) : (idxList vs).length = vs.length := by
  simp [idxList]

@[simp] theorem getElem_idxList (vs : List ℕ) {i : ℕ} (hi : i < (idxList vs).length) :
    (idxList vs)[i] = i := by
  simp [idxList]

theorem mem_idxList_iff {vs : List ℕ} {i : ℕ} : i ∈ idxList vs ↔ i < vs.length := by
  simp only [idxList, List.mem_map, Prod.exists, exists_eq_right]
  constructor
  · rintro ⟨a, ha⟩
    have h := (List.mem_zipIdx_iff_getElem? (l := vs)).mp ha
    exact (List.getElem?_eq_some_iff.mp h).1
  · intro hi
    exact ⟨vs[i], (List.mem_zipIdx_iff_getElem? (l := vs)).mpr
      (by simp [List.getElem?_eq_getElem hi])⟩

/-- Entry `i` of a Boolean mask `U`, defaulting to `false`. -/
@[expose] def bitGet (U : List Bool) (i : ℕ) : Bool :=
  U.getD i false

/-- Build a Boolean mask over index list `is` from predicate `f`. -/
@[expose] def mkMask (is : List ℕ) (f : ℕ → Bool) : List Bool :=
  is.map f

@[simp] theorem bitGet_mkMask {vs : List ℕ} (f : ℕ → Bool) {i : ℕ} (hi : i < vs.length) :
    bitGet (mkMask (idxList vs) f) i = f i := by
  have hi' : i < (idxList vs).length := by simpa [length_idxList] using hi
  have hi'' : i < (mkMask (idxList vs) f).length := by simpa [mkMask] using hi'
  rw [bitGet, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'', Option.getD_some]
  simp only [mkMask, List.getElem_map, getElem_idxList]

@[simp] theorem length_mkMask (vs : List ℕ) (f : ℕ → Bool) :
    (mkMask (idxList vs) f).length = vs.length := by
  simp [mkMask, length_idxList]

/-- Entry `(i, j)` of a Boolean matrix `M : List (List Bool)`, defaulting to `false`. -/
@[expose] def matGet (M : List (List Bool)) (i j : ℕ) : Bool :=
  (M.getD i []).getD j false

/-- Build a square Boolean matrix over index list `is` from predicate `f`. -/
@[expose] def mkMat (is : List ℕ) (f : ℕ → ℕ → Bool) : List (List Bool) :=
  is.map fun i => is.map fun j => f i j

@[simp] theorem matGet_mkMat {vs : List ℕ} (f : ℕ → ℕ → Bool) {i j : ℕ}
    (hi : i < vs.length) (hj : j < vs.length) :
    matGet (mkMat (idxList vs) f) i j = f i j := by
  have hi' : i < (idxList vs).length := by simpa [length_idxList] using hi
  have hj' : j < (idxList vs).length := by simpa [length_idxList] using hj
  have hi'' : i < (mkMat (idxList vs) f).length := by simpa [mkMat] using hi'
  have hj'' : j < ((idxList vs).map fun k => f i k).length := by simpa using hj'
  rw [matGet, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi'', Option.getD_some]
  simp only [mkMat, List.getElem_map, getElem_idxList]
  rw [List.getElem?_eq_getElem hj'', Option.getD_some]
  simp only [List.getElem_map, getElem_idxList]

private theorem length_frameBits_le (w : List Bool) :
    (frameBits w).length = 2 * w.length + 1 := by
  have hpair : ∀ u : List Bool, (u.flatMap (fun b => [true, b])).length = 2 * u.length := by
    intro u; induction u with | nil => simp | cons _ _ ih => simp [List.flatMap_cons, ih]; omega
  simp [frameBits, hpair]

private theorem length_encList_le {α : Type} (enc : α ↪ List Bool) (xs : List α) {b : ℕ}
    (hb : ∀ x ∈ xs, (enc x).length ≤ b) :
    (encList enc xs).length ≤ xs.length * (2 * b + 1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hb x (by simp)
    have hxs := ih fun y hy => hb y (by simp [hy])
    rw [encList_cons, List.length_append, length_frameBits_le, List.length_cons,
      show (xs.length + 1) * (2 * b + 1) = xs.length * (2 * b + 1) + (2 * b + 1) by
        rw [Nat.add_mul, one_mul]]
    omega

theorem length_encList_mkMat {vs : List ℕ} (f : ℕ → ℕ → Bool) :
    (encList encBits (mkMat (idxList vs) f)).length ≤ vs.length * (2 * vs.length + 1) := by
  have hrow : ∀ r ∈ mkMat (idxList vs) f, (encBits r).length ≤ vs.length := by
    intro r hr
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    simp [encBits, length_idxList]
  calc (encList encBits (mkMat (idxList vs) f)).length
      ≤ (mkMat (idxList vs) f).length * (2 * vs.length + 1) :=
        length_encList_le encBits _ hrow
    _ = vs.length * (2 * vs.length + 1) := by simp [mkMat, length_idxList]

/-- One step of Boolean matrix transitive closure (`M ∨ (M ∘ M)`). -/
@[expose] def tcStep (is : List ℕ) (M : List (List Bool)) : List (List Bool) :=
  mkMat is fun i j => matGet M i j || is.any fun k => matGet M i k && matGet M k j

/-- Iterative transitive closure of a Boolean matrix in `is.length` squaring steps. -/
@[expose] def transClose (is : List ℕ) (M : List (List Bool)) : List (List Bool) :=
  (tcStep is)^[is.length] M

theorem transClose_eq_iterate (is : List ℕ) (M : List (List Bool)) :
    transClose is M = (tcStep is)^[is.length] M := rfl

/-- Reflexive-transitive reachability on `{0, ..., m - 1}` along `true` entries of `M`. -/
@[expose] def MatReach (m : ℕ) (M : List (List Bool)) (i j : ℕ) : Prop :=
  Relation.ReflTransGen (fun a b => a < m ∧ b < m ∧ matGet M a b = true) i j

theorem matGet_tcStep_iter_imp_reach {vs : List ℕ} (M : List (List Bool)) :
    ∀ t i j, i < vs.length → j < vs.length →
      matGet ((tcStep (idxList vs))^[t] M) i j = true → MatReach vs.length M i j := by
  intro t
  induction t with
  | zero =>
    intro i j hi hj h
    exact Relation.ReflTransGen.single ⟨hi, hj, h⟩
  | succ t ih =>
    intro i j hi hj h
    rw [Function.iterate_succ_apply', tcStep, matGet_mkMat _ hi hj, Bool.or_eq_true,
      List.any_eq_true] at h
    rcases h with h1 | ⟨k, hk, hkand⟩
    · exact ih i j hi hj h1
    · rw [mem_idxList_iff] at hk
      rw [Bool.and_eq_true] at hkand
      exact (ih i k hi hk hkand.1).trans (ih k j hk hj hkand.2)

private theorem matGet_tcStep_mono {vs : List ℕ} (M : List (List Bool)) :
    ∀ t i j, i < vs.length → j < vs.length →
      matGet ((tcStep (idxList vs))^[t] M) i j = true →
      matGet ((tcStep (idxList vs))^[t + 1] M) i j = true := by
  intro t i j hi hj h
  rw [Function.iterate_succ_apply', tcStep, matGet_mkMat _ hi hj, h, Bool.true_or]

private theorem matGet_tcStep_le {vs : List ℕ} (M : List (List Bool)) {s t : ℕ} (hst : s ≤ t)
    {i j : ℕ} (hi : i < vs.length) (hj : j < vs.length)
    (h : matGet ((tcStep (idxList vs))^[s] M) i j = true) :
    matGet ((tcStep (idxList vs))^[t] M) i j = true := by
  induction hst with
  | refl => exact h
  | step _ ih => exact matGet_tcStep_mono M _ i j hi hj ih

/-- Exact reachability characterization of `transClose` on reflexive Boolean matrices. -/
theorem matGet_transClose_iff {vs : List ℕ} (M : List (List Bool))
    (hrefl : ∀ a < vs.length, matGet M a a = true) {i j : ℕ}
    (hi : i < vs.length) (hj : j < vs.length) :
    matGet (transClose (idxList vs) M) i j = true ↔ MatReach vs.length M i j := by
  constructor
  · intro h
    exact matGet_tcStep_iter_imp_reach M (idxList vs).length i j hi hj h
  · intro h
    let S (t : ℕ) : Finset (Fin vs.length) :=
      Finset.univ.filter fun k => matGet ((tcStep (idxList vs))^[t] M) i k.val = true
    have hS_sub : ∀ t, S t ⊆ S (t + 1) := fun t k hk => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact matGet_tcStep_mono M t i k.val hi k.isLt hk
    have hS0 : (⟨i, hi⟩ : Fin vs.length) ∈ S 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrefl i hi⟩
    have hex_sat : ∃ t < vs.length, S (t + 1) = S t := by
      by_contra hno
      push Not at hno
      have hcard : ∀ t ≤ vs.length, 1 + t ≤ (S t).card := by
        intro t
        induction t with
        | zero => intro _; exact Finset.card_pos.mpr ⟨⟨i, hi⟩, hS0⟩
        | succ t ih =>
          intro ht
          have hlt := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hS_sub t, (hno t (by omega)).symm⟩)
          have ih' := ih (by omega)
          omega
      have hbot := hcard vs.length le_rfl
      have htop : (S vs.length).card ≤ vs.length := (Finset.card_le_univ _).trans (by simp)
      omega
    obtain ⟨t, ht, hsat⟩ := hex_sat
    have hreach_St : ∀ {b} (hb : b < vs.length), MatReach vs.length M i b →
        (⟨b, hb⟩ : Fin vs.length) ∈ S t := by
      intro b hb hrb
      induction hrb with
      | refl =>
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact matGet_tcStep_le M (Nat.zero_le t) hi hi (hrefl i hi)
      | @tail b c _ hbc ih =>
        have hbSt := ih hbc.1
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hbSt
        have hbc_t := matGet_tcStep_le M (Nat.zero_le t) hbc.1 hbc.2.1 hbc.2.2
        have hic_t1 : matGet ((tcStep (idxList vs))^[t + 1] M) i c = true := by
          rw [Function.iterate_succ_apply', tcStep, matGet_mkMat _ hi hbc.2.1,
            Bool.or_eq_true, List.any_eq_true]
          exact Or.inr ⟨b, mem_idxList_iff.mpr hbc.1, (Bool.and_eq_true _ _).mpr ⟨hbSt, hbc_t⟩⟩
        have hcSt1 : (⟨c, hbc.2.1⟩ : Fin vs.length) ∈ S (t + 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hic_t1⟩
        rwa [hsat] at hcSt1
    have hjSt := hreach_St hj h
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hjSt
    exact matGet_tcStep_le M (by rw [length_idxList]; omega) hi hj hjSt

theorem matGet_transClose_refl {vs : List ℕ} (M : List (List Bool))
    (hrefl : ∀ a < vs.length, matGet M a a = true) {i : ℕ} (hi : i < vs.length) :
    matGet (transClose (idxList vs) M) i i = true :=
  (matGet_transClose_iff M hrefl hi hi).mpr Relation.ReflTransGen.refl

theorem matGet_transClose_trans {vs : List ℕ} (M : List (List Bool))
    (hrefl : ∀ a < vs.length, matGet M a a = true) {i j k : ℕ}
    (hi : i < vs.length) (hj : j < vs.length) (hk : k < vs.length)
    (hij : matGet (transClose (idxList vs) M) i j = true)
    (hjk : matGet (transClose (idxList vs) M) j k = true) :
    matGet (transClose (idxList vs) M) i k = true :=
  (matGet_transClose_iff M hrefl hi hk).mpr
    (((matGet_transClose_iff M hrefl hi hj).mp hij).trans
      ((matGet_transClose_iff M hrefl hj hk).mp hjk))

theorem matGet_transClose_symm {vs : List ℕ} (M : List (List Bool))
    (hrefl : ∀ a < vs.length, matGet M a a = true)
    (hsymm : ∀ a b, a < vs.length → b < vs.length → matGet M a b = true → matGet M b a = true)
    {i j : ℕ} (hi : i < vs.length) (hj : j < vs.length)
    (hij : matGet (transClose (idxList vs) M) i j = true) :
    matGet (transClose (idxList vs) M) j i = true := by
  have hrev : ∀ {x y : ℕ}, MatReach vs.length M x y → MatReach vs.length M y x := by
    intro x y hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      exact (Relation.ReflTransGen.single
        ⟨hbc.2.1, hbc.1, hsymm b c hbc.1 hbc.2.1 hbc.2.2⟩).trans ih
  exact (matGet_transClose_iff M hrefl hj hi).mpr
    (hrev ((matGet_transClose_iff M hrefl hi hj).mp hij))

theorem matGet_transClose_of_base {vs : List ℕ} (M : List (List Bool))
    (hrefl : ∀ a < vs.length, matGet M a a = true) {i j : ℕ}
    (hi : i < vs.length) (hj : j < vs.length) (h : matGet M i j = true) :
    matGet (transClose (idxList vs) M) i j = true :=
  (matGet_transClose_iff M hrefl hi hj).mpr (Relation.ReflTransGen.single ⟨hi, hj, h⟩)

/-- The finite set of equivalence classes of a Boolean equivalence matrix on `Fin m`. -/
@[expose] def eqClasses (m : ℕ) (M : List (List Bool)) : Finset (Finset (Fin m)) :=
  Finset.univ.image fun i : Fin m => Finset.univ.filter fun j : Fin m => matGet M i.val j.val = true

/-- Strictly coarsening an equivalence relation on `Fin m` strictly decreases its class count. -/
theorem eqClasses_card_lt_of_strict_coarsen {m : ℕ} (M₁ M₂ : List (List Bool))
    (hr1 : ∀ i < m, matGet M₁ i i = true)
    (hs1 : ∀ i j, i < m → j < m → matGet M₁ i j = true → matGet M₁ j i = true)
    (ht1 : ∀ i j k, i < m → j < m → k < m →
      matGet M₁ i j = true → matGet M₁ j k = true → matGet M₁ i k = true)
    (_hr2 : ∀ i < m, matGet M₂ i i = true)
    (hs2 : ∀ i j, i < m → j < m → matGet M₂ i j = true → matGet M₂ j i = true)
    (ht2 : ∀ i j k, i < m → j < m → k < m →
      matGet M₂ i j = true → matGet M₂ j k = true → matGet M₂ i k = true)
    (hsub : ∀ i j, i < m → j < m → matGet M₁ i j = true → matGet M₂ i j = true)
    (hstrict : ∃ i < m, ∃ j < m, matGet M₂ i j = true ∧ matGet M₁ i j = false) :
    (eqClasses m M₂).card < (eqClasses m M₁).card := by
  classical
  have _ := hs1; have _ := ht1
  obtain ⟨i₀, hi₀, j₀, hj₀, h2ij, h1ij⟩ := hstrict
  let cl (M : List (List Bool)) (a : Fin m) : Finset (Fin m) :=
    Finset.univ.filter fun b : Fin m => matGet M a.val b.val = true
  have hcl2_eq : ∀ a b : Fin m, matGet M₂ a.val b.val = true → cl M₂ a = cl M₂ b := by
    intro a b hab
    ext c
    simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hac => ht2 b.val a.val c.val b.isLt a.isLt c.isLt
        (hs2 a.val b.val a.isLt b.isLt hab) hac,
      fun hbc => ht2 a.val b.val c.val a.isLt b.isLt c.isLt hab hbc⟩
  have hcl1_ne : cl M₁ ⟨i₀, hi₀⟩ ≠ cl M₁ ⟨j₀, hj₀⟩ := by
    intro heq
    have hj_mem : (⟨j₀, hj₀⟩ : Fin m) ∈ cl M₁ ⟨j₀, hj₀⟩ := by simp [cl, hr1 j₀ hj₀]
    rw [← heq] at hj_mem
    simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and] at hj_mem
    exact Bool.false_ne_true (h1ij.symm.trans hj_mem)
  let φ : Finset (Fin m) → Finset (Fin m) := fun C =>
    if h : C.Nonempty then cl M₂ h.choose else ∅
  have hφ_eq : ∀ a : Fin m, φ (cl M₁ a) = cl M₂ a := by
    intro a
    have hne : (cl M₁ a).Nonempty := ⟨a, by simp [cl, hr1 a.val a.isLt]⟩
    simp only [φ, hne, ↓reduceDIte]
    have hch := hne.choose_spec
    simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and] at hch
    exact hcl2_eq hne.choose a
      (hs2 a.val _ a.isLt hne.choose.isLt (hsub a.val _ a.isLt hne.choose.isLt hch))
  have hsub_img : eqClasses m M₂ ⊆ ((eqClasses m M₁).erase (cl M₁ ⟨j₀, hj₀⟩)).image φ := by
    intro D hD
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hD
    by_cases hcl_eq : cl M₁ a = cl M₁ ⟨j₀, hj₀⟩
    · refine Finset.mem_image.mpr ⟨cl M₁ ⟨i₀, hi₀⟩,
        Finset.mem_erase.mpr ⟨hcl1_ne, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, ?_⟩
      rw [hφ_eq ⟨i₀, hi₀⟩]
      have ha_in : a ∈ cl M₁ ⟨j₀, hj₀⟩ := by rw [← hcl_eq]; simp [cl, hr1 a.val a.isLt]
      simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and] at ha_in
      exact hcl2_eq ⟨i₀, hi₀⟩ a
        (ht2 i₀ j₀ a.val hi₀ hj₀ a.isLt h2ij (hsub j₀ a.val hj₀ a.isLt ha_in))
    · refine Finset.mem_image.mpr ⟨cl M₁ a,
        Finset.mem_erase.mpr ⟨hcl_eq, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, hφ_eq a⟩
  have hmem_j : cl M₁ ⟨j₀, hj₀⟩ ∈ eqClasses m M₁ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  calc (eqClasses m M₂).card
      ≤ (((eqClasses m M₁).erase (cl M₁ ⟨j₀, hj₀⟩)).image φ).card := Finset.card_le_card hsub_img
    _ ≤ ((eqClasses m M₁).erase (cl M₁ ⟨j₀, hj₀⟩)).card := Finset.card_image_le
    _ < (eqClasses m M₁).card := Finset.card_erase_lt_of_mem hmem_j

/-- Any decreasing endomorphism of indexed masks over `idxList vs` reaches a fixed point in
`vs.length` iterations. -/
theorem decreasing_mask_fixed {vs : List ℕ} (step : List Bool → List Bool) (U : List Bool)
    (hU : ∃ f, U = mkMask (idxList vs) f)
    (hmk : ∀ M, ∃ f, step M = mkMask (idxList vs) f)
    (hdec : ∀ M i, i < vs.length → bitGet (step M) i = true → bitGet M i = true) :
    step (step^[vs.length] U) = step^[vs.length] U := by
  let S (t : ℕ) := step^[t] U
  let setOf (M : List Bool) : Finset (Fin vs.length) :=
    Finset.univ.filter fun a : Fin vs.length => bitGet M a.val = true
  have hS_mk : ∀ t, ∃ f, S t = mkMask (idxList vs) f := fun t => by
    cases t with
    | zero => exact hU
    | succ t =>
      rw [show S (t + 1) = step (S t) from Function.iterate_succ_apply' _ _ _]; exact hmk _
  have hsub_s : ∀ t, setOf (S (t + 1)) ⊆ setOf (S t) := fun t a ha => by
    simp only [setOf, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [show S (t + 1) = step (S t) from Function.iterate_succ_apply' _ _ _] at ha
    exact hdec (S t) a.val a.isLt ha
  by_contra hne
  have hstep_ne : ∀ t ≤ vs.length, S (t + 1) ≠ S t := by
    intro t ht heq
    apply hne
    have hc : ∀ k, S (t + k) = S t := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : S (t + (k + 1)) = step (S (t + k)) := by
          change step^[t + k + 1] U = step (step^[t + k] U)
          exact Function.iterate_succ_apply' _ _ _
        rw [hstep, ih]
        exact (Function.iterate_succ_apply' step t U).symm.trans heq
    have h1 := hc (vs.length - t); have h2 := hc (vs.length - t + 1)
    rw [Nat.add_sub_of_le ht] at h1
    rw [show t + (vs.length - t + 1) = vs.length + 1 by omega] at h2
    exact (show step (S vs.length) = S (vs.length + 1) from
      (Function.iterate_succ_apply' _ _ _).symm).trans (h2.trans h1.symm)
  have hcard : ∀ t ≤ vs.length + 1, (setOf (S t)).card + t ≤ (setOf (S 0)).card := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have hne_set : setOf (S (t + 1)) ≠ setOf (S t) := by
        intro heq
        apply hstep_ne t (by omega)
        obtain ⟨f1, hf1⟩ := hS_mk (t + 1)
        obtain ⟨f2, hf2⟩ := hS_mk t
        rw [hf1, hf2]
        refine List.map_congr_left fun a ha => ?_
        rw [mem_idxList_iff] at ha
        have hiff : (⟨a, ha⟩ : Fin vs.length) ∈ setOf (S (t + 1)) ↔
            (⟨a, ha⟩ : Fin vs.length) ∈ setOf (S t) := by rw [heq]
        simp only [setOf, Finset.mem_filter, Finset.mem_univ, true_and, hf1, hf2,
          bitGet_mkMask _ ha] at hiff
        exact Bool.eq_iff_iff.mpr hiff
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_s t, hne_set⟩)
      have ih' := ih (by omega)
      omega
  have hbot := hcard (vs.length + 1) le_rfl
  have htop : (setOf (S 0)).card ≤ vs.length := (Finset.card_le_univ _).trans (by simp)
  omega

/-- Every finite nonempty directed graph has a vertex in a sink strongly connected component. -/
theorem exists_sink_of_nonempty {vs : List ℕ} {M : List (List Bool)} {U : List Bool}
    (hrefl : ∀ i < vs.length, matGet M i i = true)
    (htrans : ∀ i j k, i < vs.length → j < vs.length → k < vs.length →
      matGet M i j = true → matGet M j k = true → matGet M i k = true)
    (hne : ∃ i < vs.length, bitGet U i = true) :
    ∃ i < vs.length, bitGet U i = true ∧
      ∀ j < vs.length, bitGet U j = true → matGet M i j = true → matGet M j i = true := by
  classical
  let V : Finset (Fin vs.length) := Finset.univ.filter fun i => bitGet U i.val = true
  have hVne : V.Nonempty := by
    obtain ⟨i, hi, hUi⟩ := hne
    exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUi⟩⟩
  let outSet (i : Fin vs.length) : Finset (Fin vs.length) :=
    V.filter fun k => matGet M i.val k.val = true
  obtain ⟨i, hiV, hmin⟩ := Finset.exists_min_image V (fun x => (outSet x).card) hVne
  refine ⟨i.val, i.isLt, (Finset.mem_filter.mp hiV).2, fun j hj hUj hij => ?_⟩
  let jF : Fin vs.length := ⟨j, hj⟩
  have hjV : jF ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUj⟩
  have hsub : outSet jF ⊆ outSet i := by
    intro k hk
    obtain ⟨hkV, hjk⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hkV, htrans i.val j k.val i.isLt hj k.isLt hij hjk⟩
  have heq : outSet jF = outSet i := Finset.eq_of_subset_of_card_le hsub (hmin jF hjV)
  have hi_mem : i ∈ outSet i := Finset.mem_filter.mpr ⟨hiV, hrefl i.val i.isLt⟩
  rw [← heq] at hi_mem
  exact (Finset.mem_filter.mp hi_mem).2

end IndexedMasksAndMatrices

section PolyTimeMatrixPrimitives

private def encodeFramed {α : Type} (enc : α ↪ List Bool) (xs : List α) : List Bool :=
  xs.flatMap fun x => (enc x).flatMap (fun b => [true, b]) ++ [false, false]

private theorem encodeFramed_cons {α : Type} (enc : α ↪ List Bool) (x : α) (xs : List α) :
    encodeFramed enc (x :: xs) =
      ((enc x).flatMap (fun b => [true, b]) ++ [false, false]) ++ encodeFramed enc xs := by
  simp [encodeFramed]

private theorem length_pairFlatMap (w : List Bool) :
    (w.flatMap (fun b => [true, b])).length = 2 * w.length := by
  induction w with
  | nil => simp
  | cons _ _ ih => simp [List.flatMap_cons, ih]; omega

private theorem pairFlatMap_getD (w : List Bool) {q : ℕ} (hq : q < w.length) :
    (w.flatMap (fun b => [true, b])).getD (2 * q) false = true ∧
    (w.flatMap (fun b => [true, b])).getD (2 * q + 1) false = w[q]'hq := by
  have h2 : ∀ b : Bool, ([true, b] : List Bool).length = 2 := fun _ => rfl
  have h0 := PaperLib.Computability.getD_flatMap_const h2 w false hq (j := 0) (by omega)
  have h1 := PaperLib.Computability.getD_flatMap_const h2 w false hq (j := 1) (by omega)
  simpa [Nat.mul_comm] using And.intro h0 h1

private theorem encodeFramed_pair_props {α : Type} (enc : α ↪ List Bool) (x : α) (xs : List α) :
    let m := (enc x).length
    let L := encodeFramed enc (x :: xs)
    (encodeFramed enc xs).length % 2 = 0 ∧
    L.length / 2 = m + 1 + (encodeFramed enc xs).length / 2 ∧
    (∀ (q : ℕ) (hq : q < m), L.getD (2 * q) false = true ∧
      L.getD (2 * q + 1) false = (enc x)[q]'hq) ∧
    L.getD (2 * m) false = false ∧
    (∀ q, L.getD (2 * (m + 1 + q)) false = (encodeFramed enc xs).getD (2 * q) false ∧
          L.getD (2 * (m + 1 + q) + 1) false = (encodeFramed enc xs).getD (2 * q + 1) false) := by
  have heven : ∀ (ys : List α), (encodeFramed enc ys).length % 2 = 0 := by
    intro ys; induction ys with
    | nil => simp [encodeFramed]
    | cons y ys ih =>
      simp only [encodeFramed_cons, List.length_append, length_pairFlatMap, List.length_cons,
        List.length_nil]
      omega
  have hblk_len : ((enc x).flatMap (fun b => [true, b]) ++ [false, false]).length =
      2 * (enc x).length + 2 := by
    rw [List.length_append, length_pairFlatMap]; rfl
  refine ⟨heven xs, ?_, ?_, ?_, ?_⟩
  · simp only [encodeFramed_cons, List.length_append, hblk_len]; have := heven xs; omega
  · intro q hq
    have hlt : 2 * q + 1 < ((enc x).flatMap (fun b => [true, b])).length := by
      rw [length_pairFlatMap]; omega
    rcases pairFlatMap_getD (enc x) hq with ⟨h0, h1⟩
    have hL : encodeFramed enc (x :: xs) =
        (enc x).flatMap (fun b => [true, b]) ++ ([false, false] ++ encodeFramed enc xs) := by
      simp [encodeFramed_cons, List.append_assoc]
    rw [hL]
    constructor
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD, h0]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
        ← List.getD_eq_getElem?_getD, h1]
  · have hL : encodeFramed enc (x :: xs) =
        (enc x).flatMap (fun b => [true, b]) ++ ([false, false] ++ encodeFramed enc xs) := by
      simp [encodeFramed_cons, List.append_assoc]
    rw [hL, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [length_pairFlatMap]), length_pairFlatMap, Nat.sub_self]
    rfl
  · intro q
    rw [encodeFramed_cons]
    constructor
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hblk_len]; omega), hblk_len,
        show 2 * ((enc x).length + 1 + q) - (2 * (enc x).length + 2) = 2 * q by omega]
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hblk_len]; omega), hblk_len,
        show 2 * ((enc x).length + 1 + q) + 1 - (2 * (enc x).length + 2) = 2 * q + 1 by omega]

private theorem rawDelimCount_encodeFramed_length {α : Type} (enc : α ↪ List Bool) (xs : List α) :
    rawDelimCount (encodeFramed enc xs) ((encodeFramed enc xs).length / 2) = xs.length := by
  induction xs with
  | nil => simp [encodeFramed, rawDelimCount]
  | cons x xs ih =>
    obtain ⟨_, hdiv, hbit, hdel, hrest⟩ := encodeFramed_pair_props enc x xs
    set m := (enc x).length
    set L := encodeFramed enc (x :: xs)
    have hpre : ((List.range m).filter fun q => !(L.getD (2 * q) false)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro q hq; rw [(hbit q (List.mem_range.mp hq)).1]; decide
    have hmid : ([m].filter fun q => !(L.getD (2 * q) false)).length = 1 := by
      rw [List.filter_cons, List.filter_nil, hdel]; rfl
    have hpost : (((List.range ((encodeFramed enc xs).length / 2)).map (m + 1 + ·)).filter
        fun q => !(L.getD (2 * q) false)).length = xs.length := by
      rw [List.filter_map, List.length_map, ← ih]; congr 1
      exact List.filter_congr fun q _ => by rw [Function.comp_apply, (hrest q).1]
    simp only [rawDelimCount]
    rw [hdiv, List.range_add, List.range_succ, List.filter_append, List.filter_append,
      List.length_append, List.length_append, hpre, hmid, hpost, List.length_cons]
    omega

private theorem rawExtractBits_encodeFramed {α : Type} (enc : α ↪ List Bool) (xs : List α) (k : ℕ) :
    rawExtractBits (encodeFramed enc xs) k =
      match xs[k]? with | some x => enc x | none => [] := by
  induction xs generalizing k with
  | nil => simp [encodeFramed, rawExtractBits]
  | cons x xs ih =>
    obtain ⟨_, hdiv, hbit, hdel, hrest⟩ := encodeFramed_pair_props enc x xs
    set m := (enc x).length
    set L := encodeFramed enc (x :: xs)
    have hdc_pre : ∀ p ≤ m, rawDelimCount L p = 0 := fun p hp => by
      rw [rawDelimCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro q hq; rw [(hbit q (lt_of_lt_of_le (List.mem_range.mp hq) hp)).1]; decide
    have hdc_post : ∀ q, rawDelimCount L (m + 1 + q) =
        1 + rawDelimCount (encodeFramed enc xs) q := fun q => by
      simp only [rawDelimCount]
      rw [List.range_add, List.range_succ, List.filter_append, List.filter_append,
        List.length_append, List.length_append]
      have h0 : ((List.range m).filter fun r => !(L.getD (2 * r) false)).length = 0 := by
        simpa [rawDelimCount] using hdc_pre m le_rfl
      have h1 : ([m].filter fun r => !(L.getD (2 * r) false)).length = 1 := by
        rw [List.filter_cons, List.filter_nil, hdel]; rfl
      have h2 : (((List.range q).map (m + 1 + ·)).filter
          fun r => !(L.getD (2 * r) false)).length = rawDelimCount (encodeFramed enc xs) q := by
        rw [List.filter_map, List.length_map]; simp only [rawDelimCount]; congr 1
        exact List.filter_congr fun r _ => by rw [Function.comp_apply, (hrest r).1]
      rw [h0, h1, h2, Nat.zero_add]; rfl
    rw [rawExtractBits, hdiv, List.range_add, List.range_succ, List.flatMap_append,
      List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
    have hmid : (if L.getD (2 * m) false && decide (rawDelimCount L m = k) then
        [L.getD (2 * m + 1) false] else []) = [] := by rw [hdel]; simp
    rw [hmid, List.append_nil]
    cases k with
    | zero =>
      have hpre : ((List.range m).flatMap fun p =>
          if L.getD (2 * p) false && decide (rawDelimCount L p = 0) then
            [L.getD (2 * p + 1) false] else []) = enc x := by
        have hmap : ∀ p ∈ List.range m,
            (if L.getD (2 * p) false && decide (rawDelimCount L p = 0) then
              [L.getD (2 * p + 1) false] else []) = [(enc x).getD p false] := by
          intro p hp
          have hpm : p < m := List.mem_range.mp hp
          rcases hbit p hpm with ⟨hb0, hb1⟩
          rw [hb0, hdc_pre p hpm.le, hb1, List.getD_eq_getElem _ _ hpm]; rfl
        rw [List.flatMap_congr hmap]
        have hrec : ∀ w : List Bool,
            (List.range w.length).flatMap (fun p => [w.getD p false]) = w := by
          intro w; induction w with
          | nil => simp
          | cons b bs ihw =>
            rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
            simpa using ihw
        exact hrec (enc x)
      have hpost : ((List.range ((encodeFramed enc xs).length / 2)).flatMap fun q =>
          if L.getD (2 * (m + 1 + q)) false && decide (rawDelimCount L (m + 1 + q) = 0) then
            [L.getD (2 * (m + 1 + q) + 1) false] else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro q _; rw [hdc_post q]; simp
      rw [hpre, hpost, List.append_nil]; rfl
    | succ k' =>
      have hpre : ((List.range m).flatMap fun p =>
          if L.getD (2 * p) false && decide (rawDelimCount L p = k' + 1) then
            [L.getD (2 * p + 1) false] else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro p hp; rw [hdc_pre p (Nat.le_of_lt (List.mem_range.mp hp))]; simp
      have hpost : ((List.range ((encodeFramed enc xs).length / 2)).flatMap fun q =>
          if L.getD (2 * (m + 1 + q)) false && decide (rawDelimCount L (m + 1 + q) = k' + 1) then
            [L.getD (2 * (m + 1 + q) + 1) false] else []) =
          rawExtractBits (encodeFramed enc xs) k' := by
        rw [rawExtractBits]
        refine List.flatMap_congr fun q _ => ?_
        rw [(hrest q).1, (hrest q).2, hdc_post q]
        have hpred : (1 + rawDelimCount (encodeFramed enc xs) q = k' + 1) ↔
            (rawDelimCount (encodeFramed enc xs) q = k') := by omega
        simp [hpred]
      rw [hpre, hpost, List.nil_append, ih k']; rfl

private theorem computableInPolyTime_encList_length {α : Type} (enc : α ↪ List Bool) :
    _root_.Computability.ComputableInPolyTime (encList enc) unaryUnit List.length := by
  have hbr : HasCslibEncoding (encodeFramed enc) (encList enc) :=
    HasCslibEncoding.of_framedList fun _ => rfl
  have hraw : _root_.Computability.ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun L : List Bool => rawDelimCount L (L.length / 2)) :=
    ((computableInPolyTime_id _).prodMk
      (pdiv (plen (computableInPolyTime_id _)) (pconst 2))).comp computableInPolyTime_rawDelimCount
  exact hbr.of_cslib.comp
    (computableInPolyTime_reencode_along hraw (encodeFramed enc) (fun _ => rfl)
      fun xs => congrArg unaryUnit (rawDelimCount_encodeFramed_length enc xs).symm)

private theorem computableInPolyTime_encList_bits_getD :
    _root_.Computability.ComputableInPolyTime
      (encodeProdList (encList encBits) unaryUnit) encBits
      (fun p : List (List Bool) × ℕ => p.1.getD p.2 []) := by
  have hbr : HasCslibEncoding (encodeFramed encBits) (encList encBits) :=
    HasCslibEncoding.of_framedList fun _ => rfl
  have hpair : _root_.Computability.ComputableInPolyTime
      (encodeProdList (encList encBits) unaryUnit)
      (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (fun p : List (List Bool) × ℕ => (encodeFramed encBits p.1, p.2)) :=
    (pfst.comp (hbr.of_cslib.comp (computableInPolyTime_encode_raw _))).prodMk psnd
  exact (hpair.comp computableInPolyTime_rawExtractBits).of_eq fun p => by
    simp only [Function.comp_apply, rawExtractBits_encodeFramed, List.getD_eq_getElem?_getD]
    cases p.1[p.2]? <;> rfl

private theorem computableInPolyTime_encList_unary_getD :
    _root_.Computability.ComputableInPolyTime
      (encodeProdList (encList encUnary) unaryUnit) unaryUnit
      (fun p : List ℕ × ℕ => p.1.getD p.2 0) := by
  have hbr : HasCslibEncoding (encodeFramed encUnary) (encList encUnary) :=
    HasCslibEncoding.of_framedList fun _ => rfl
  have hpair : _root_.Computability.ComputableInPolyTime
      (encodeProdList (encList encUnary) unaryUnit)
      (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (fun p : List ℕ × ℕ => (encodeFramed encUnary p.1, p.2)) :=
    (pfst.comp (hbr.of_cslib.comp (computableInPolyTime_encode_raw _))).prodMk psnd
  exact (plen (hpair.comp computableInPolyTime_rawExtractBits)).of_eq fun p => by
    simp only [Function.comp_apply, rawExtractBits_encodeFramed, List.getD_eq_getElem?_getD]
    cases p.1[p.2]? with
    | none => rfl
    | some d => simp [encUnary_apply]

theorem computableInPolyTime_allConst {γ : Type} {ι : Type*} {encIn : γ ↪ List Bool}
    (l : List ι) {f : γ → ι → Bool}
    (hf : ∀ i ∈ l, MultiTapePolyTime (fun x => f x i) encIn encBool) :
    MultiTapePolyTime (fun x => l.all (f x)) encIn encBool := by
  induction l with
  | nil => exact (pconst true : _root_.Computability.ComputableInPolyTime encIn encodeBool _)
  | cons a l ih =>
    have ha := hf a List.mem_cons_self
    have hl := ih fun i hi => hf i (List.mem_cons_of_mem a hi)
    exact (ha.and hl).of_eq fun _ => rfl

theorem computableInPolyTime_idxList {γ : Type} {encIn : γ ↪ List Bool}
    {vs : γ → List ℕ} (hvs : MultiTapePolyTime vs encIn (encList encNatBits)) :
    MultiTapePolyTime (fun x => idxList (vs x)) encIn (encList encUnary) := by
  have hlen : _root_.Computability.ComputableInPolyTime encIn unaryUnit (fun x => (vs x).length) :=
    hvs.comp (computableInPolyTime_encList_length encNatBits)
  have hblk : _root_.Computability.ComputableInPolyTime (encodeProdList encIn unaryUnit)
      (id : List Bool → List Bool) (fun q : γ × ℕ => List.replicate q.2 true ++ [false]) :=
    papp (polyTime_list_replicate psnd (pconst true)) (pconst [false])
  have hbuild := hlen.build_flatMap_bool hblk
  have hbr : HasCslibEncoding
      (fun l : List ℕ => l.flatMap fun d => List.replicate d true ++ [false]) (encList encUnary) :=
    HasCslibEncoding.of_unaryTokenList fun _ => rfl
  have htok : _root_.Computability.ComputableInPolyTime encIn
      (fun l : List ℕ => l.flatMap fun d => List.replicate d true ++ [false])
      (fun x => idxList (vs x)) :=
    computableInPolyTime_of_encode_eq hbuild fun x => by
      have hidx : idxList (vs x) = List.range (vs x).length := by
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ => by simp
      simp [hidx]
  exact htok.comp hbr.to_cslib

theorem computableInPolyTime_bitGet {γ : Type} {encIn : γ ↪ List Bool}
    {U : γ → List Bool} {i : γ → ℕ}
    (hU : MultiTapePolyTime U encIn encBits) (hi : MultiTapePolyTime i encIn encUnary) :
    MultiTapePolyTime (fun x => bitGet (U x) (i x)) encIn encBool :=
  pget_d hU (hi.comp (instHasCslibEncodingUnary.of_cslib))

theorem computableInPolyTime_matGet {γ : Type} {encIn : γ ↪ List Bool}
    {M : γ → List (List Bool)} {i j : γ → ℕ}
    (hM : MultiTapePolyTime M encIn (encList encBits))
    (hi : MultiTapePolyTime i encIn encUnary) (hj : MultiTapePolyTime j encIn encUnary) :
    MultiTapePolyTime (fun x => matGet (M x) (i x) (j x)) encIn encBool :=
  pget_d
    ((hM.prodMk (hi.comp instHasCslibEncodingUnary.of_cslib)).comp
      computableInPolyTime_encList_bits_getD)
    (hj.comp instHasCslibEncodingUnary.of_cslib)

private theorem computableInPolyTime_frameBits_raw :
    _root_.Computability.ComputableInPolyTime (id : List Bool → List Bool) id frameBits := by
  have hblk : _root_.Computability.ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) unaryUnit) (id : List Bool → List Bool)
      (fun q : List Bool × ℕ => [true, q.1.getD q.2 false]) :=
    polyTime_list_cons (pconst true) (polyTime_list_cons (pget_d pfst psnd) (pconst []))
  have hbuild := (plen (computableInPolyTime_id _)).build_flatMap_bool hblk
  exact (papp hbuild (pconst [false])).of_eq fun w => by
    simp only [frameBits, id_eq]
    congr 1
    induction w with
    | nil => simp
    | cons b bs ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        List.flatMap_cons]
      simpa using congrArg ([true, b] ++ ·) ih

theorem computableInPolyTime_mkMask {γ : Type} {encIn : γ ↪ List Bool}
    {is : γ → List ℕ} {f : γ → ℕ → Bool}
    (his : MultiTapePolyTime is encIn (encList encUnary))
    (hf : MultiTapePolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair encIn encUnary) encBool) :
    MultiTapePolyTime (fun x => mkMask (is x) (f x)) encIn encBits := by
  have hfProd : _root_.Computability.ComputableInPolyTime
      (encodeProdList encIn unaryUnit) encodeBool (fun p : γ × ℕ => f p.1 p.2) :=
    computableInPolyTime_of_cslib hf
  have hlen : _root_.Computability.ComputableInPolyTime encIn unaryUnit (fun x => (is x).length) :=
    his.comp (computableInPolyTime_encList_length encUnary)
  have helem : _root_.Computability.ComputableInPolyTime (encodeProdList encIn unaryUnit) encodeBool
      (fun q : γ × ℕ => f q.1 ((is q.1).getD q.2 0)) :=
    (pfst.prodMk (((pfst.comp his).prodMk psnd).comp computableInPolyTime_encList_unary_getD)).comp
      hfProd
  exact (hlen.build_bool_list helem).of_eq fun x => by
    refine List.ext_getElem (by simp [mkMask]) fun k hk₁ hk₂ => ?_
    simp only [mkMask, List.getElem_map, List.getElem_range]
    have hk' : k < (is x).length := by simpa [mkMask] using hk₂
    exact congrArg (f x) (List.getD_eq_getElem _ _ hk')

private theorem encList_eq_flatMap {α : Type} (enc : α ↪ List Bool) (xs : List α) :
    encList enc xs = xs.flatMap fun x => frameBits (enc x) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [encList_cons, ih]

private theorem pair_fst_poly {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    MultiTapePolyTime (Prod.fst : α × β → α) (encPair encA encB) encA :=
  (instHasCslibEncodingProd (ea := fun a => encA a) (eb := fun b => encB b)).of_cslib.comp pfst

private theorem pair_snd_poly {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    MultiTapePolyTime (Prod.snd : α × β → β) (encPair encA encB) encB :=
  (instHasCslibEncodingProd (ea := fun a => encA a) (eb := fun b => encB b)).of_cslib.comp psnd

theorem computableInPolyTime_mkMat {γ : Type} {encIn : γ ↪ List Bool}
    {is : γ → List ℕ} {f : γ → ℕ → ℕ → Bool}
    (his : MultiTapePolyTime is encIn (encList encUnary))
    (hf : MultiTapePolyTime (fun p : (γ × ℕ) × ℕ => f p.1.1 p.1.2 p.2)
      (encPair (encPair encIn encUnary) encUnary) encBool) :
    MultiTapePolyTime (fun x => mkMat (is x) (f x)) encIn (encList encBits) := by
  have hrow : MultiTapePolyTime (fun q : γ × ℕ => mkMask (is q.1) (f q.1 q.2))
      (encPair encIn encUnary) encBits :=
    computableInPolyTime_mkMask ((pair_fst_poly encIn encUnary).comp his) hf
  have hrowProd : _root_.Computability.ComputableInPolyTime
      (encodeProdList encIn unaryUnit) (id : List Bool → List Bool)
      (fun q : γ × ℕ => mkMask (is q.1) (f q.1 q.2)) :=
    computableInPolyTime_of_cslib hrow
  have hlen : _root_.Computability.ComputableInPolyTime encIn unaryUnit (fun x => (is x).length) :=
    his.comp (computableInPolyTime_encList_length encUnary)
  have hblk : _root_.Computability.ComputableInPolyTime (encodeProdList encIn unaryUnit)
      (id : List Bool → List Bool)
      (fun q : γ × ℕ => frameBits (mkMask (is q.1) (f q.1 ((is q.1).getD q.2 0)))) :=
    ((pfst.prodMk (((pfst.comp his).prodMk psnd).comp computableInPolyTime_encList_unary_getD)).comp
      hrowProd).comp computableInPolyTime_frameBits_raw
  have hbuild := hlen.build_flatMap_bool hblk
  exact computableInPolyTime_of_encode_eq hbuild fun x => by
    rw [encList_eq_flatMap]
    simp only [mkMat, List.flatMap_map, encBits, Function.Embedding.refl_apply, id_eq]
    have hrec : ∀ (l : List ℕ) (g : ℕ → List Bool),
        l.flatMap g = (List.range l.length).flatMap (fun i => g (l.getD i 0)) := by
      intro l g; induction l with
      | nil => simp
      | cons a as ih =>
        rw [List.flatMap_cons, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
          List.flatMap_map]
        simpa using congrArg (g a ++ ·) ih
    exact hrec (is x) (fun a => frameBits (mkMask (is x) (f x a)))

theorem computableInPolyTime_tcStep :
    MultiTapePolyTime
      (fun p : List ℕ × List (List Bool) => tcStep p.1 p.2)
      (encPair (encList encUnary) (encList encBits)) (encList encBits) := by
  let encP := encPair (encList encUnary) (encList encBits)
  have his := pair_fst_poly (encList encUnary) (encList encBits)
  have hM := pair_snd_poly (encList encUnary) (encList encBits)
  refine computableInPolyTime_mkMat his ?_
  let encPI := encPair encP encUnary
  let encPIJ := encPair encPI encUnary
  have hp := (pair_fst_poly encPI encUnary).comp (pair_fst_poly encP encUnary)
  have hi := (pair_fst_poly encPI encUnary).comp (pair_snd_poly encP encUnary)
  have hj := pair_snd_poly encPI encUnary
  have hbase := computableInPolyTime_matGet (hp.comp hM) hi hj
  have hlen : _root_.Computability.ComputableInPolyTime encPIJ unaryUnit
      (fun q : ((List ℕ × List (List Bool)) × ℕ) × ℕ => q.1.1.1.length) :=
    (hp.comp his).comp (computableInPolyTime_encList_length encUnary)
  have hP : _root_.Computability.ComputableInPolyTime (encodeProdList encPIJ unaryUnit) encodeBool
      (fun r : (((List ℕ × List (List Bool)) × ℕ) × ℕ) × ℕ =>
        let k := r.1.1.1.1.getD r.2 0
        matGet r.1.1.1.2 r.1.1.2 k && matGet r.1.1.1.2 k r.1.2) := by
    let hk : _root_.Computability.ComputableInPolyTime (encodeProdList encPIJ unaryUnit) encUnary
        (fun r => r.1.1.1.1.getD r.2 0) :=
      (((pfst.comp (hp.comp his)).prodMk psnd).comp computableInPolyTime_encList_unary_getD).comp
        instHasCslibEncodingUnary.to_cslib
    have hM' : _root_.Computability.ComputableInPolyTime (encodeProdList encPIJ unaryUnit)
        (encList encBits) (fun r => r.1.1.1.2) := pfst.comp (hp.comp hM)
    have hi' : _root_.Computability.ComputableInPolyTime (encodeProdList encPIJ unaryUnit)
        encUnary (fun r => r.1.1.2) := pfst.comp hi
    have hj' : _root_.Computability.ComputableInPolyTime (encodeProdList encPIJ unaryUnit)
        encUnary (fun r => r.1.2) := pfst.comp hj
    have h1 := pget_d ((hM'.prodMk (hi'.comp instHasCslibEncodingUnary.of_cslib)).comp
      computableInPolyTime_encList_bits_getD) (hk.comp instHasCslibEncodingUnary.of_cslib)
    have h2 := pget_d ((hM'.prodMk (hk.comp instHasCslibEncodingUnary.of_cslib)).comp
      computableInPolyTime_encList_bits_getD) (hj'.comp instHasCslibEncodingUnary.of_cslib)
    exact h1.and h2
  have hany : _root_.Computability.ComputableInPolyTime encPIJ encodeBool
      (fun q : ((List ℕ × List (List Bool)) × ℕ) × ℕ =>
        q.1.1.1.any fun k => matGet q.1.1.2 q.1.2 k && matGet q.1.1.2 k q.2) :=
    (hlen.exists_lt hP).of_eq fun q => by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range]
      constructor
      · rintro ⟨r, hr, hval⟩
        refine ⟨q.1.1.1[r]'hr, List.getElem_mem hr, ?_⟩
        rwa [List.getD_eq_getElem _ _ hr] at hval
      · rintro ⟨k, hk, hval⟩
        rcases List.mem_iff_getElem.mp hk with ⟨r, hr, rfl⟩
        refine ⟨r, hr, ?_⟩
        rwa [List.getD_eq_getElem _ _ hr]
  exact hbase.or hany

private def decodeFramedBits (L : List Bool) : List (List Bool) :=
  (List.range (rawDelimCount L (L.length / 2))).map (rawExtractBits L)

private theorem decodeFramedBits_encodeFramed (M : List (List Bool)) :
    decodeFramedBits (encodeFramed encBits M) = M := by
  refine List.ext_getElem (by simp [decodeFramedBits, rawDelimCount_encodeFramed_length])
    fun i hi₁ hi₂ => ?_
  simp only [decodeFramedBits, List.getElem_map, List.getElem_range, rawExtractBits_encodeFramed,
    List.getElem?_eq_getElem hi₂]
  rfl

theorem computableInPolyTime_transClose {γ : Type} {encIn : γ ↪ List Bool}
    {vs : γ → List ℕ} {M : γ → List (List Bool)}
    (hvs : MultiTapePolyTime vs encIn (encList encNatBits))
    (hM : MultiTapePolyTime M encIn (encList encBits))
    (hbound : PolyBounded (fun x => (encIn x).length) fun x => (vs x).length) :
    MultiTapePolyTime (fun x => transClose (idxList (vs x)) (M x)) encIn (encList encBits) := by
  have hbr : HasCslibEncoding (encodeFramed encBits) (encList encBits) :=
    HasCslibEncoding.of_framedList fun _ => rfl
  have his := computableInPolyTime_idxList hvs
  have hcnt : _root_.Computability.ComputableInPolyTime encIn unaryUnit
      (fun x => (idxList (vs x)).length) :=
    his.comp (computableInPolyTime_encList_length encUnary)
  have hinit : _root_.Computability.ComputableInPolyTime encIn (id : List Bool → List Bool)
      (fun x => encodeFramed encBits (M x)) :=
    (hM.comp hbr.of_cslib).comp (computableInPolyTime_encode_raw _)
  let stepRaw : (γ × ℕ) × List Bool → List Bool :=
    fun q => encodeFramed encBits (tcStep (idxList (vs q.1.1)) (decodeFramedBits q.2))
  have hstepRaw : _root_.Computability.ComputableInPolyTime
      (encodeProdList (encodeProdList encIn unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) stepRaw := by
    let eS := encodeProdList (encodeProdList encIn unaryUnit) (id : List Bool → List Bool)
    have hL : _root_.Computability.ComputableInPolyTime eS (id : List Bool → List Bool) Prod.snd :=
      psnd
    have hnumRows : _root_.Computability.ComputableInPolyTime eS unaryUnit
        (fun q => rawDelimCount q.2 (q.2.length / 2)) :=
      (hL.prodMk (pdiv (plen hL) (pconst 2))).comp computableInPolyTime_rawDelimCount
    have hrowOf : ∀ {δ δΓ : Type} [Finite δΓ] {ed : δ → List δΓ} {fL : δ → List Bool} {fi : δ → ℕ},
        _root_.Computability.ComputableInPolyTime ed (id : List Bool → List Bool) fL →
        _root_.Computability.ComputableInPolyTime ed unaryUnit fi →
        _root_.Computability.ComputableInPolyTime ed (id : List Bool → List Bool)
          (fun z => (decodeFramedBits (fL z)).getD (fi z) []) := by
      intro δ δΓ _ ed fL fi hfL hfi
      have hcntL : _root_.Computability.ComputableInPolyTime ed unaryUnit
          (fun z => rawDelimCount (fL z) ((fL z).length / 2)) :=
        (hfL.prodMk (pdiv (plen hfL) (pconst 2))).comp computableInPolyTime_rawDelimCount
      exact (ComputableInPolyTime.ite (plt hfi hcntL)
        ((hfL.prodMk hfi).comp computableInPolyTime_rawExtractBits) (pconst [])).of_eq fun z => by
          by_cases hlt : fi z < rawDelimCount (fL z) ((fL z).length / 2)
          · simp [hlt, decodeFramedBits]
          · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact (List.getD_eq_default _ _ (by simp [decodeFramedBits]; omega)).symm
    have hm : _root_.Computability.ComputableInPolyTime eS unaryUnit
        (fun q => (vs q.1.1).length) :=
      (pfst.comp pfst).comp (hvs.comp (computableInPolyTime_encList_length encNatBits))
    let eSI := encodeProdList eS unaryUnit
    let eSIJ := encodeProdList eSI unaryUnit
    have hget : ∀ {δ δΓ : Type} [Finite δΓ] {ed : δ → List δΓ} {fL : δ → List Bool}
        {fi fj : δ → ℕ},
        _root_.Computability.ComputableInPolyTime ed (id : List Bool → List Bool) fL →
        _root_.Computability.ComputableInPolyTime ed unaryUnit fi →
        _root_.Computability.ComputableInPolyTime ed unaryUnit fj →
        _root_.Computability.ComputableInPolyTime ed encodeBool
          (fun z => matGet (decodeFramedBits (fL z)) (fi z) (fj z)) :=
      fun hfL hfi hfj => pget_d (hrowOf hfL hfi) hfj
    have hcell : _root_.Computability.ComputableInPolyTime eSIJ encodeBool
        (fun r =>
          matGet (decodeFramedBits r.1.1.2) r.1.2 r.2 ||
            (List.range (vs r.1.1.1.1).length).any fun k =>
              matGet (decodeFramedBits r.1.1.2) r.1.2 k &&
                matGet (decodeFramedBits r.1.1.2) k r.2) := by
      have hbase : _root_.Computability.ComputableInPolyTime eSIJ encodeBool
          (fun r => matGet (decodeFramedBits r.1.1.2) r.1.2 r.2) :=
        hget (ed := eSIJ) (pfst.comp (pfst.comp psnd)) (pfst.comp psnd) psnd
      have hP : _root_.Computability.ComputableInPolyTime (encodeProdList eSIJ unaryUnit) encodeBool
          (fun z => matGet (decodeFramedBits z.1.1.1.2) z.1.1.2 z.2 &&
            matGet (decodeFramedBits z.1.1.1.2) z.2 z.1.2) :=
        (hget (ed := encodeProdList eSIJ unaryUnit)
            (pfst.comp (pfst.comp (pfst.comp psnd))) (pfst.comp (pfst.comp psnd)) psnd).and
          (hget (ed := encodeProdList eSIJ unaryUnit)
            (pfst.comp (pfst.comp (pfst.comp psnd))) psnd (pfst.comp psnd))
      exact hbase.or ((pfst.comp (pfst.comp hm)).exists_lt hP)
    have hrowB : _root_.Computability.ComputableInPolyTime eSI (id : List Bool → List Bool)
        (fun r => (List.range (vs r.1.1.1).length).map fun j =>
          matGet (decodeFramedBits r.1.2) r.2 j ||
            (List.range (vs r.1.1.1).length).any fun k =>
              matGet (decodeFramedBits r.1.2) r.2 k &&
                matGet (decodeFramedBits r.1.2) k j) :=
      (pfst.comp hm).build_bool_list hcell
    have hrowFramed : _root_.Computability.ComputableInPolyTime eSI (id : List Bool → List Bool)
        (fun r => ((List.range (vs r.1.1.1).length).map fun j =>
          matGet (decodeFramedBits r.1.2) r.2 j ||
            (List.range (vs r.1.1.1).length).any fun k =>
              matGet (decodeFramedBits r.1.2) r.2 k &&
                matGet (decodeFramedBits r.1.2) k j).flatMap
          (fun b => [true, b]) ++ [false, false]) :=
      papp (hrowB.comp computableInPolyTime_frameBits_raw) (pconst [false]) |>.of_eq fun r => by
        simp [frameBits, List.append_assoc]
    exact (hm.build_flatMap_bool hrowFramed).of_eq fun q => by
      have hidx : idxList (vs q.1.1) = List.range (vs q.1.1).length :=
        List.ext_getElem (by simp) fun i _ _ => by simp
      simp [stepRaw, encodeFramed, tcStep, mkMat, hidx, List.flatMap_map, encBits]
  have hinv : ∀ (x : γ) (k : ℕ),
      iterUnary stepRaw (fun z => encodeFramed encBits (M z)) x k =
        encodeFramed encBits ((tcStep (idxList (vs x)))^[k] (M x)) := by
    intro x k
    induction k with
    | zero => simp [iterUnary_zero]
    | succ k ih =>
      rw [iterUnary_succ, ih, Function.iterate_succ_apply']
      simp [stepRaw, decodeFramedBits_encodeFramed]
  rcases hbound with ⟨pV, hpV⟩
  rcases hinit.exists_output_length_poly with ⟨pInit, hpInit⟩
  let S : Polynomial ℕ := pInit + pV * (Polynomial.C 2 * pV + Polynomial.C 2)
  have hiter := hcnt.iterate_unary hinit hstepRaw S fun x j _ => by
    rw [hinv x j]
    cases j with
    | zero =>
      have h0 := hpInit x
      simp only [Function.iterate_zero, id_eq, S, Polynomial.eval_add] at h0 ⊢
      omega
    | succ j' =>
      rw [Function.iterate_succ_apply']
      set M' := (tcStep (idxList (vs x)))^[j'] (M x)
      have hrowLen : ∀ r ∈ tcStep (idxList (vs x)) M', r.length = (vs x).length := by
        intro r hr
        rcases List.mem_map.mp hr with ⟨_, _, rfl⟩
        simp [length_idxList]
      have hflen : (encodeFramed encBits (tcStep (idxList (vs x)) M')).length ≤
          (vs x).length * (2 * (vs x).length + 2) := by
        have haux : ∀ (rows : List (List Bool)), (∀ r ∈ rows, r.length = (vs x).length) →
            (encodeFramed encBits rows).length = rows.length * (2 * (vs x).length + 2) := by
          intro rows hrows
          induction rows with
          | nil => simp [encodeFramed]
          | cons r rs ih =>
            have hr := hrows r (by simp)
            have hrs := ih fun s hs => hrows s (by simp [hs])
            rw [encodeFramed_cons, List.length_append, List.length_append, length_pairFlatMap,
              show (encBits r).length = (vs x).length from hr, hrs,
              show ([false, false] : List Bool).length = 2 by rfl, List.length_cons,
              Nat.add_mul, one_mul]
            omega
        rw [haux _ hrowLen]
        simp [tcStep, mkMat, length_idxList]
      have hv : (vs x).length ≤ pV.eval (encIn x).length := hpV x
      have h2 : 2 * (vs x).length + 2 ≤ 2 * pV.eval (encIn x).length + 2 := by omega
      have hmul : (vs x).length * (2 * (vs x).length + 2) ≤
          pV.eval (encIn x).length * (2 * pV.eval (encIn x).length + 2) :=
        Nat.mul_le_mul hv h2
      simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      exact hflen.trans (hmul.trans (Nat.le_add_left _ _))
  have hres : _root_.Computability.ComputableInPolyTime encIn (encodeFramed encBits)
      (fun x => transClose (idxList (vs x)) (M x)) :=
    computableInPolyTime_of_encode_eq hiter fun x => by
      rw [hinv x (idxList (vs x)).length]; rfl
  exact hres.comp hbr.to_cslib

theorem computableInPolyTime_bitsAnyId {γ : Type} {encIn : γ ↪ List Bool}
    {M : γ → List Bool} (hM : MultiTapePolyTime M encIn encBits) :
    MultiTapePolyTime (fun x => (M x).any id) encIn encBool :=
  ((plen hM).exists_lt (pget_d (pfst.comp hM) psnd)).of_eq fun x => by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, id_eq, Function.comp_apply]
    constructor
    · rintro ⟨i, hi, hval⟩
      refine ⟨(M x)[i]'hi, List.getElem_mem hi, ?_⟩
      rwa [List.getD_eq_getElem _ _ hi] at hval
    · rintro ⟨b, hb, rfl⟩
      rcases List.mem_iff_getElem.mp hb with ⟨i, hi, hget⟩
      refine ⟨i, hi, ?_⟩
      rw [List.getD_eq_getElem _ _ hi, hget]

end PolyTimeMatrixPrimitives

end PaperLib.CSP
