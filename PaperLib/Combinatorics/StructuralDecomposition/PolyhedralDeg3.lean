module

public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralMap
public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralStar

/-!
# Degree-3 Local Star Geometry and Dart-Reuse Reduction Permutations

Constructs the local star geometry and dart-reuse permutations (`deg3Inv`, `deg3Rot`) used in the
unified degree-$3$ vertex reduction of a `PolyhedralMap`:

1. **General Orbit Helpers**: `dartVertEquivOfMap` and `five_le_natCard_vert_of_twelve_lt`.
2. **Degree-$3$ Local Star (`deg3Dart`, `deg3Opp`, `deg3Prev`, `deg3Next`, `deg3Cut`)**:
   distinctness of the $12$ local darts, `deg3Cut ↔ faceSize = 3 ↔ graph.Adj`, and
   opposite-vertex non-incidence lemmas for both uncut and cut faces.
3. **Dart-Reuse Permutations (`deg3Inv`, `deg3Rot`)**: explicit fixed-point-free involution and
   vertex rotation on the kept-dart subtype `{e : D // deg3Keep M d₀ e}`, together with exact
   vertex-orbit identification `deg3VertEquiv`, `no_loops`, `no_parallel`, $3$-vertex-connectivity,
   and monodromy transitivity.
-/

@[expose] public section

namespace SimpleGraph

section PolyhedralDeg3

open Equiv Equiv.Perm TauCeti

/-! ### 1. General Orbit, Cardinality, and `Fin 3` Helpers -/

/-- Cyclic `Fin 3` arithmetic helper: `i + 2 + 1 = i`. -/
theorem fin3_add2_add1 (i : Fin 3) : i + 2 + 1 = i := by fin_cases i <;> decide

/-- Cyclic `Fin 3` arithmetic helper: `i + 1 + 2 = i`. -/
theorem fin3_add1_add2 (i : Fin 3) : i + 1 + 2 = i := by fin_cases i <;> decide

/-- Cyclic `Fin 3` arithmetic helper: `i + 1 + 1 = i + 2`. -/
theorem fin3_add1_add1 (i : Fin 3) : i + 1 + 1 = i + 2 := by fin_cases i <;> decide

/-- Cyclic `Fin 3` inequality: `i ≠ i + 1`. -/
theorem fin3_ne_add1 (i : Fin 3) : i ≠ i + 1 := by fin_cases i <;> decide

/-- Cyclic `Fin 3` inequality: `i ≠ i + 2`. -/
theorem fin3_ne_add2 (i : Fin 3) : i ≠ i + 2 := by fin_cases i <;> decide

/-- Exhaustive $3$-way case split in `Fin 3` relative to `i`. -/
theorem fin3_cases3 (i j : Fin 3) : j = i ∨ j = i + 1 ∨ j = i + 2 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Every polyhedral map with more than $12$ darts has at least $5$ vertices. -/
theorem five_le_natCard_vert_of_twelve_lt {D : Type} [Fintype D] (M : PolyhedralMap D)
    (h12 : 12 < Fintype.card D) : 5 ≤ Nat.card M.Vert := by
  classical
  let : Fintype M.Vert := @Fintype.ofFinite _ (Quotient.finite _)
  have h4 : 4 ≤ Fintype.card M.Vert := by
    have := M.four_le_natCard_vert
    rwa [Nat.card_eq_fintype_card] at this
  by_contra hlt
  rw [Nat.card_eq_fintype_card] at hlt
  have hV4 : Fintype.card M.Vert = 4 := by omega
  have hdeg_le : ∀ v : M.Vert, M.degree v ≤ 3 := fun v ↦ by
    let S : Finset D := Finset.univ.filter fun d : D ↦ M.vertOf d = v
    have hS : S.card = M.degree v := by
      rw [M.degree_def, ← Set.ncard_coe_finset]
      congr 1; ext d; simp [S]
    have hinj : Set.InjOn (fun d : D ↦ M.vertOf (M.inv d)) (S : Set D) := by
      intro d₁ hd₁ d₂ hd₂ hEq
      have hv1 : M.vertOf d₁ = v := (Finset.mem_filter.mp hd₁).2
      have hv2 : M.vertOf d₂ = v := (Finset.mem_filter.mp hd₂).2
      exact M.no_parallel d₁ d₂ (M.vertOf_eq_iff.mp (hv1.trans hv2.symm))
        (M.vertOf_eq_iff.mp hEq)
    have hsub : S.image (fun d ↦ M.vertOf (M.inv d)) ⊆ Finset.univ.erase v := by
      intro w hw
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hw
      have hv : M.vertOf d = v := (Finset.mem_filter.mp hd).2
      exact Finset.mem_erase.mpr ⟨hv ▸ M.vertOf_inv_ne d, Finset.mem_univ _⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, hV4, hS] at hle
    exact hle
  have hsum : ∑ v : M.Vert, M.degree v = Fintype.card D := by
    have hcard : ∀ v : M.Vert,
        M.degree v = (Finset.univ.filter fun d : D ↦ M.vertOf d = v).card := fun v ↦ by
      rw [M.degree_def, ← Set.ncard_coe_finset]
      congr 1; ext d; simp
    simp_rw [hcard]
    rw [← Finset.card_biUnion]
    · congr 1; ext d; simp
    · intro u _ v _ huv
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
      rintro d ⟨_, rfl⟩ ⟨_, hEq⟩
      exact huv hEq
  have hle12 : Fintype.card D ≤ 12 := by
    calc Fintype.card D = ∑ v : M.Vert, M.degree v := hsum.symm
      _ ≤ ∑ _v : M.Vert, 3 := Finset.sum_le_sum fun v _ ↦ hdeg_le v
      _ = 12 := by simp [hV4]
  omega

/-- Build an equivalence `dartVert σ ≃ Y` from a surjective `σ`-invariant map whose fibers lie
in single `σ`-cycles. -/
noncomputable def dartVertEquivOfMap {X Y : Type} (σ : Perm X) (f : X → Y)
    (hinv : ∀ x, f (σ x) = f x) (hsurj : Function.Surjective f)
    (hfib : ∀ x₁ x₂, f x₁ = f x₂ → σ.SameCycle x₁ x₂) :
    dartVert σ ≃ Y :=
  have hinv_zpow : ∀ (z : ℤ) (x : X), f ((σ ^ z) x) = f x := fun z ↦ by
    have hinv_symm : ∀ x, f (σ⁻¹ x) = f x := fun x ↦ by
      have := hinv (σ⁻¹ x); simpa using this.symm
    refine Int.induction_on z (fun x ↦ rfl) (fun n ih x ↦ ?_) (fun n ih x ↦ ?_)
    · rw [zpow_add_one, Perm.mul_apply, ih, hinv]
    · rw [zpow_sub_one, Perm.mul_apply, ih, hinv_symm]
  { toFun := Quotient.lift f fun a b hab ↦ by
      rcases hab with ⟨z, rfl⟩
      exact (hinv_zpow z a).symm
    invFun := fun y ↦ dartVertMk σ (hsurj y).choose
    left_inv := fun q ↦ Quotient.inductionOn q fun x ↦
      dartVertMk_eq_iff.mpr (hfib _ x (hsurj (f x)).choose_spec)
    right_inv := fun y ↦ (hsurj y).choose_spec }

@[simp]
theorem dartVertEquivOfMap_mk {X Y : Type} (σ : Perm X) (f : X → Y)
    (hinv : ∀ x, f (σ x) = f x) (hsurj : Function.Surjective f)
    (hfib : ∀ x₁ x₂, f x₁ = f x₂ → σ.SameCycle x₁ x₂) (x : X) :
    dartVertEquivOfMap σ f hinv hsurj hfib (dartVertMk σ x) = f x := rfl

/-! ### 2. Local Star Definitions around a Degree-3 Vertex -/

/-- The `i`-th outgoing dart around `M.vertOf d₀` (`i : Fin 3`). -/
def deg3Dart {D : Type} [Fintype D] (M : PolyhedralMap D) (d₀ : D) (i : Fin 3) : D :=
  (M.rot ^ i.val) d₀

/-- The opposite dart `M.inv (deg3Dart M d₀ i)` at the `i`-th neighbor of `M.vertOf d₀`. -/
def deg3Opp {D : Type} [Fintype D] (M : PolyhedralMap D) (d₀ : D) (i : Fin 3) : D :=
  M.inv (deg3Dart M d₀ i)

/-- The predecessor dart `M.rot⁻¹ (deg3Opp M d₀ i)` at the `i`-th neighbor. -/
def deg3Prev {D : Type} [Fintype D] (M : PolyhedralMap D) (d₀ : D) (i : Fin 3) : D :=
  M.rot⁻¹ (deg3Opp M d₀ i)

/-- The successor dart `M.rot (deg3Opp M d₀ i)` at the `i`-th neighbor. -/
def deg3Next {D : Type} [Fintype D] (M : PolyhedralMap D) (d₀ : D) (i : Fin 3) : D :=
  M.rot (deg3Opp M d₀ i)

/-- Boolean indicator recording whether the `i`-th incident face around `M.vertOf d₀` is a
triangle (`M.faceRot (a (i + 1)) = x i`). -/
def deg3Cut {D : Type} [Fintype D] [DecidableEq D] (M : PolyhedralMap D) (d₀ : D)
    (i : Fin 3) : Bool :=
  decide (M.faceRot (deg3Opp M d₀ (i + 1)) = deg3Prev M d₀ i)

/-- Predicate identifying the darts kept in the degree-$3$ vertex reduction around `d₀`. -/
def deg3Keep {D : Type} [Fintype D] [DecidableEq D] (M : PolyhedralMap D) (d₀ : D)
    (e : D) : Prop :=
  ∀ i : Fin 3, deg3Cut M d₀ i = true →
    e ≠ deg3Dart M d₀ i ∧ e ≠ deg3Opp M d₀ (i + 1)

/-- Total dart-reuse involution on `D` swapping `d i ↔ a (i + 1)` and preserving all other
darts. -/
def deg3InvFun {D : Type} [Fintype D] [DecidableEq D] (M : PolyhedralMap D) (d₀ : D)
    (e : D) : D :=
  if e = deg3Dart M d₀ 0 then deg3Opp M d₀ 1
  else if e = deg3Dart M d₀ 1 then deg3Opp M d₀ 2
  else if e = deg3Dart M d₀ 2 then deg3Opp M d₀ 0
  else if e = deg3Opp M d₀ 1 then deg3Dart M d₀ 0
  else if e = deg3Opp M d₀ 2 then deg3Dart M d₀ 1
  else if e = deg3Opp M d₀ 0 then deg3Dart M d₀ 2
  else M.inv e

/-- Total dart-reuse vertex rotation on `D` splicing kept `{d i, a i}` darts between `x i` and
`y i` at each neighbor `u i`. -/
def deg3RotFun {D : Type} [Fintype D] [DecidableEq D] (M : PolyhedralMap D) (d₀ : D)
    (e : D) : D :=
  let nextAt (i : Fin 3) : D :=
    if deg3Cut M d₀ i = false then deg3Dart M d₀ i
    else if deg3Cut M d₀ (i + 2) = false then deg3Opp M d₀ i else deg3Next M d₀ i
  let afterD (i : Fin 3) : D :=
    if deg3Cut M d₀ (i + 2) = false then deg3Opp M d₀ i else deg3Next M d₀ i
  if e = deg3Prev M d₀ 0 then nextAt 0
  else if e = deg3Prev M d₀ 1 then nextAt 1
  else if e = deg3Prev M d₀ 2 then nextAt 2
  else if e = deg3Dart M d₀ 0 then afterD 0
  else if e = deg3Dart M d₀ 1 then afterD 1
  else if e = deg3Dart M d₀ 2 then afterD 2
  else if e = deg3Opp M d₀ 0 then deg3Next M d₀ 0
  else if e = deg3Opp M d₀ 1 then deg3Next M d₀ 1
  else if e = deg3Opp M d₀ 2 then deg3Next M d₀ 2
  else M.rot e

/-- Explicit inverse of `deg3RotFun` on kept darts. -/
def deg3RotInvFun {D : Type} [Fintype D] [DecidableEq D] (M : PolyhedralMap D) (d₀ : D)
    (e : D) : D :=
  let prevAt (i : Fin 3) : D :=
    if deg3Cut M d₀ (i + 2) = false then deg3Opp M d₀ i
    else if deg3Cut M d₀ i = false then deg3Dart M d₀ i else deg3Prev M d₀ i
  let beforeA (i : Fin 3) : D :=
    if deg3Cut M d₀ i = false then deg3Dart M d₀ i else deg3Prev M d₀ i
  if e = deg3Next M d₀ 0 then prevAt 0
  else if e = deg3Next M d₀ 1 then prevAt 1
  else if e = deg3Next M d₀ 2 then prevAt 2
  else if e = deg3Opp M d₀ 0 then beforeA 0
  else if e = deg3Opp M d₀ 1 then beforeA 1
  else if e = deg3Opp M d₀ 2 then beforeA 2
  else if e = deg3Dart M d₀ 0 then deg3Prev M d₀ 0
  else if e = deg3Dart M d₀ 1 then deg3Prev M d₀ 1
  else if e = deg3Dart M d₀ 2 then deg3Prev M d₀ 2
  else M.rot⁻¹ e

/-- Vertex-orbit projection on `D` sending `d i ↦ u i` and all other darts `e ↦ M.vertOf e`. -/
def deg3VertVal {D : Type} [Fintype D] [DecidableEq D] (M : PolyhedralMap D) (d₀ : D)
    (e : D) : M.Vert :=
  if e = deg3Dart M d₀ 0 then M.vertOf (deg3Opp M d₀ 0)
  else if e = deg3Dart M d₀ 1 then M.vertOf (deg3Opp M d₀ 1)
  else if e = deg3Dart M d₀ 2 then M.vertOf (deg3Opp M d₀ 2)
  else M.vertOf e

/-! ### 3. Local Star Distinctness and Triangle Characterizations -/

section StarNoDec

variable {D : Type} [Fintype D] (M : PolyhedralMap D) (d₀ : D)

theorem deg3Dart_rot (hdeg : M.degree (M.vertOf d₀) = 3) (i : Fin 3) :
    M.rot (deg3Dart M d₀ i) = deg3Dart M d₀ (i + 1) := by
  have hlen3 : (permCycleList M.rot d₀).length = 3 := by
    rw [permCycleList_length, ← hdeg, M.degree_def]
    congr 1; ext z; simp only [Set.mem_ofPred_eq, M.vertOf_eq_iff]
    exact ⟨Perm.SameCycle.symm, Perm.SameCycle.symm⟩
  have hrot3 : (M.rot ^ 3) d₀ = d₀ := by
    have := permCycleList_pow_length M.rot d₀; rwa [hlen3] at this
  fin_cases i
  · rfl
  · simp [deg3Dart, pow_succ']
  · simpa [deg3Dart, pow_succ'] using hrot3

theorem deg3Dart_rot_inv (hdeg : M.degree (M.vertOf d₀) = 3) (i : Fin 3) :
    M.rot⁻¹ (deg3Dart M d₀ i) = deg3Dart M d₀ (i + 2) := by
  apply M.rot.injective
  simp [deg3Dart_rot M d₀ hdeg, fin3_add2_add1]

theorem deg3Dart_vertOf (i : Fin 3) : M.vertOf (deg3Dart M d₀ i) = M.vertOf d₀ := by
  fin_cases i
  · rfl
  · simp [deg3Dart, pow_succ']
  · simp [deg3Dart, pow_succ']

theorem vertOf_eq_deg3_iff (hdeg : M.degree (M.vertOf d₀) = 3) (z : D) :
    M.vertOf z = M.vertOf d₀ ↔ ∃ i : Fin 3, z = deg3Dart M d₀ i := by
  have hlen3 : (permCycleList M.rot d₀).length = 3 := by
    rw [permCycleList_length, ← hdeg, M.degree_def]
    congr 1; ext w; simp only [Set.mem_ofPred_eq, M.vertOf_eq_iff]
    exact ⟨Perm.SameCycle.symm, Perm.SameCycle.symm⟩
  constructor
  · intro hz
    have hmem : z ∈ permCycleList M.rot d₀ :=
      (mem_permCycleList_iff M.rot d₀ z).mpr (M.vertOf_eq_iff.mp hz.symm)
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmem
    rw [List.mem_range] at hk
    have hk3 : k < 3 := by have := hlen3; simp only [permCycleList_length] at this; omega
    exact ⟨⟨k, hk3⟩, rfl⟩
  · rintro ⟨i, rfl⟩; exact deg3Dart_vertOf M d₀ i

theorem deg3Dart_injective (hdeg : M.degree (M.vertOf d₀) = 3) :
    Function.Injective (deg3Dart M d₀) := by
  intro i j hij
  have hrot := deg3Dart_rot M d₀ hdeg
  have h01 : deg3Dart M d₀ 0 ≠ deg3Dart M d₀ 1 := (M.rot_ne_self d₀).symm
  have h12' : deg3Dart M d₀ 1 ≠ deg3Dart M d₀ 2 := fun h ↦
    h01 (M.rot.injective (by rw [hrot 0, hrot 1]; exact h))
  have h02 : deg3Dart M d₀ 0 ≠ deg3Dart M d₀ 2 := fun h ↦ by
    have := congrArg M.rot h; rw [hrot 0, hrot 2] at this; exact h01 this.symm
  fin_cases i <;> fin_cases j <;> simp_all

theorem deg3Opp_injective (hdeg : M.degree (M.vertOf d₀) = 3) :
    Function.Injective (deg3Opp M d₀) := fun _ _ h ↦
  deg3Dart_injective M d₀ hdeg (M.inv.injective h)

theorem deg3Nbr_ne_center (i : Fin 3) : M.vertOf (deg3Opp M d₀ i) ≠ M.vertOf d₀ :=
  deg3Dart_vertOf M d₀ i ▸ M.vertOf_inv_ne (deg3Dart M d₀ i)

theorem deg3Nbr_injective (hdeg : M.degree (M.vertOf d₀) = 3) :
    Function.Injective (fun i : Fin 3 ↦ M.vertOf (deg3Opp M d₀ i)) := fun i j hij ↦
  deg3Dart_injective M d₀ hdeg (M.no_parallel (deg3Dart M d₀ i) (deg3Dart M d₀ j)
    (M.vertOf_eq_iff.mp ((deg3Dart_vertOf M d₀ i).trans (deg3Dart_vertOf M d₀ j).symm))
    (M.vertOf_eq_iff.mp hij))

theorem deg3Prev_vertOf (i : Fin 3) :
    M.vertOf (deg3Prev M d₀ i) = M.vertOf (deg3Opp M d₀ i) :=
  M.vertOf_rot_inv (deg3Opp M d₀ i)

theorem deg3Next_vertOf (i : Fin 3) :
    M.vertOf (deg3Next M d₀ i) = M.vertOf (deg3Opp M d₀ i) :=
  M.vertOf_rot (deg3Opp M d₀ i)

theorem deg3Prev_ne_opp (i : Fin 3) : deg3Prev M d₀ i ≠ deg3Opp M d₀ i := fun h ↦
  M.rot_ne_self (deg3Opp M d₀ i) (by have := congrArg M.rot h; simpa [deg3Prev] using this.symm)

theorem deg3Next_ne_opp (i : Fin 3) : deg3Next M d₀ i ≠ deg3Opp M d₀ i :=
  M.rot_ne_self (deg3Opp M d₀ i)

theorem deg3Prev_ne_next (i : Fin 3) : deg3Prev M d₀ i ≠ deg3Next M d₀ i := fun h ↦ by
  have hrot2 : (M.rot ^ 2) (deg3Opp M d₀ i) = deg3Opp M d₀ i := by
    have := congrArg M.rot h; simp [deg3Prev, deg3Next] at this
    simpa [pow_succ'] using this.symm
  have hle : M.degree (M.vertOf (deg3Opp M d₀ i)) ≤ 2 := by
    rw [M.degree_def]
    have hsub : {z : D | M.vertOf z = M.vertOf (deg3Opp M d₀ i)} ⊆
        ({deg3Opp M d₀ i, deg3Next M d₀ i} : Set D) := fun z hz ↦ by
      obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp (M.vertOf_eq_iff.mp hz.symm)
      have h2 : ∀ m : ℕ, (M.rot ^ m) (deg3Opp M d₀ i) = deg3Opp M d₀ i ∨
          (M.rot ^ m) (deg3Opp M d₀ i) = deg3Next M d₀ i := fun m ↦ by
        induction m with
        | zero => left; rfl
        | succ m ih =>
          rw [pow_succ', Perm.mul_apply]
          rcases ih with hm | hm
          · right; rw [hm]; rfl
          · left; rw [hm]; simpa [deg3Next, pow_succ'] using hrot2
      rcases h2 k with h0 | h1
      · left; exact hk.symm.trans h0
      · right; exact hk.symm.trans h1
    calc ({z : D | M.vertOf z = M.vertOf (deg3Opp M d₀ i)} : Set D).ncard
        ≤ ({deg3Opp M d₀ i, deg3Next M d₀ i} : Set D).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 2 := by
          calc ({deg3Opp M d₀ i, deg3Next M d₀ i} : Set D).ncard
              ≤ ({deg3Next M d₀ i} : Set D).ncard + 1 := Set.ncard_insert_le _ _
            _ = 2 := by rw [Set.ncard_singleton]
  have := M.three_le_degree (M.vertOf (deg3Opp M d₀ i)); omega

theorem deg3Dart_ne_opp (i j : Fin 3) : deg3Dart M d₀ i ≠ deg3Opp M d₀ j := fun h ↦
  deg3Nbr_ne_center M d₀ j (by rw [← h, deg3Dart_vertOf])

theorem deg3Dart_ne_prev (i j : Fin 3) : deg3Dart M d₀ i ≠ deg3Prev M d₀ j := fun h ↦
  deg3Nbr_ne_center M d₀ j (by rw [← deg3Prev_vertOf, ← h, deg3Dart_vertOf])

theorem deg3Dart_ne_next (i j : Fin 3) : deg3Dart M d₀ i ≠ deg3Next M d₀ j := fun h ↦
  deg3Nbr_ne_center M d₀ j (by rw [← deg3Next_vertOf, ← h, deg3Dart_vertOf])

theorem deg3Opp_ne_prev (hdeg : M.degree (M.vertOf d₀) = 3) (i j : Fin 3) :
    deg3Opp M d₀ i ≠ deg3Prev M d₀ j := fun h ↦ by
  have hij : i = j := deg3Nbr_injective M d₀ hdeg
    (show M.vertOf (deg3Opp M d₀ i) = M.vertOf (deg3Opp M d₀ j) by
      rw [h, deg3Prev_vertOf])
  subst hij; exact (deg3Prev_ne_opp M d₀ i).symm h

theorem deg3Opp_ne_next (hdeg : M.degree (M.vertOf d₀) = 3) (i j : Fin 3) :
    deg3Opp M d₀ i ≠ deg3Next M d₀ j := fun h ↦ by
  have hij : i = j := deg3Nbr_injective M d₀ hdeg
    (show M.vertOf (deg3Opp M d₀ i) = M.vertOf (deg3Opp M d₀ j) by
      rw [h, deg3Next_vertOf])
  subst hij; exact (deg3Next_ne_opp M d₀ i).symm h

theorem deg3Prev_ne_next_all (hdeg : M.degree (M.vertOf d₀) = 3) (i j : Fin 3) :
    deg3Prev M d₀ i ≠ deg3Next M d₀ j := fun h ↦ by
  have hij : i = j := deg3Nbr_injective M d₀ hdeg
    (show M.vertOf (deg3Opp M d₀ i) = M.vertOf (deg3Opp M d₀ j) by
      rw [← deg3Prev_vertOf, ← deg3Next_vertOf, h])
  subst hij; exact deg3Prev_ne_next M d₀ i h

theorem deg3Prev_injective (hdeg : M.degree (M.vertOf d₀) = 3) :
    Function.Injective (deg3Prev M d₀) := fun i j h ↦
  deg3Nbr_injective M d₀ hdeg
    (show M.vertOf (deg3Opp M d₀ i) = M.vertOf (deg3Opp M d₀ j) by
      rw [← deg3Prev_vertOf, ← deg3Prev_vertOf, h])

theorem deg3Next_injective (hdeg : M.degree (M.vertOf d₀) = 3) :
    Function.Injective (deg3Next M d₀) := fun i j h ↦
  deg3Nbr_injective M d₀ hdeg
    (show M.vertOf (deg3Opp M d₀ i) = M.vertOf (deg3Opp M d₀ j) by
      rw [← deg3Next_vertOf, ← deg3Next_vertOf, h])

theorem deg3Prev_faceRot (i : Fin 3) : M.faceRot (deg3Prev M d₀ i) = deg3Dart M d₀ i := by
  rw [PolyhedralMap.faceRot_def]; simp [deg3Prev, deg3Opp]

theorem deg3Dart_faceRot (hdeg : M.degree (M.vertOf d₀) = 3) (i : Fin 3) :
    M.faceRot (deg3Dart M d₀ i) = deg3Opp M d₀ (i + 1) := by
  rw [PolyhedralMap.faceRot_def]; simp [deg3Dart_rot M d₀ hdeg, deg3Opp]

theorem deg3Opp_faceRot (i : Fin 3) :
    M.faceRot (deg3Opp M d₀ (i + 1)) = M.inv (deg3Next M d₀ (i + 1)) := by
  rw [PolyhedralMap.faceRot_def]; rfl

theorem deg3Face_injective (hdeg : M.degree (M.vertOf d₀) = 3) :
    Function.Injective (fun i : Fin 3 ↦ M.faceOf (deg3Dart M d₀ i)) := fun i j h ↦
  deg3Dart_injective M d₀ hdeg (M.same_vert_same_face_eq
    ((deg3Dart_vertOf M d₀ i).trans (deg3Dart_vertOf M d₀ j).symm) h)

theorem deg3Prev_faceOf (i : Fin 3) :
    M.faceOf (deg3Prev M d₀ i) = M.faceOf (deg3Dart M d₀ i) := by
  rw [← M.faceOf_faceRot (deg3Prev M d₀ i), deg3Prev_faceRot]

theorem deg3Opp_faceOf (hdeg : M.degree (M.vertOf d₀) = 3) (i : Fin 3) :
    M.faceOf (deg3Opp M d₀ (i + 1)) = M.faceOf (deg3Dart M d₀ i) := by
  rw [← deg3Dart_faceRot M d₀ hdeg i, M.faceOf_faceRot]

theorem deg3Center_incident_iff (hdeg : M.degree (M.vertOf d₀) = 3) (f : M.Face) :
    M.Incident (M.vertOf d₀) f ↔ ∃ i : Fin 3, f = M.faceOf (deg3Dart M d₀ i) := by
  constructor
  · rintro ⟨e, hev, rfl⟩
    obtain ⟨i, rfl⟩ := (vertOf_eq_deg3_iff M d₀ hdeg e).mp hev; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨deg3Dart M d₀ i, deg3Dart_vertOf M d₀ i, rfl⟩

/-- The opposite neighbor `u i` is never incident to the opposite face `F (i + 1)`. -/
theorem deg3Nbr_not_incident_oppFace (hdeg : M.degree (M.vertOf d₀) = 3) (i : Fin 3) :
    ¬ M.Incident (M.vertOf (deg3Opp M d₀ i)) (M.faceOf (deg3Dart M d₀ (i + 1))) := by
  intro hI
  have hFne : M.faceOf (deg3Dart M d₀ i) ≠ M.faceOf (deg3Dart M d₀ (i + 1)) := fun h ↦
    fin3_ne_add1 i (deg3Face_injective M d₀ hdeg h)
  have hv1 : M.Incident (M.vertOf d₀) (M.faceOf (deg3Dart M d₀ i)) :=
    ⟨deg3Dart M d₀ i, deg3Dart_vertOf M d₀ i, rfl⟩
  have hv2 : M.Incident (M.vertOf d₀) (M.faceOf (deg3Dart M d₀ (i + 1))) :=
    ⟨deg3Dart M d₀ (i + 1), deg3Dart_vertOf M d₀ (i + 1), rfl⟩
  have hu1_1 : M.Incident (M.vertOf (deg3Opp M d₀ (i + 1))) (M.faceOf (deg3Dart M d₀ i)) :=
    ⟨deg3Opp M d₀ (i + 1), rfl, deg3Opp_faceOf M d₀ hdeg i⟩
  have hu1_2 :
      M.Incident (M.vertOf (deg3Opp M d₀ (i + 1))) (M.faceOf (deg3Dart M d₀ (i + 1))) :=
    ⟨deg3Prev M d₀ (i + 1), deg3Prev_vertOf M d₀ (i + 1), deg3Prev_faceOf M d₀ (i + 1)⟩
  have hui_1 : M.Incident (M.vertOf (deg3Opp M d₀ i)) (M.faceOf (deg3Dart M d₀ i)) :=
    ⟨deg3Prev M d₀ i, deg3Prev_vertOf M d₀ i, deg3Prev_faceOf M d₀ i⟩
  rcases M.common_verts_subsingleton_or_pair hFne hv1 hv2 hu1_1 hu1_2 hui_1 hI with h | h | h
  · exact deg3Nbr_ne_center M d₀ (i + 1) h.symm
  · exact deg3Nbr_ne_center M d₀ i h.symm
  · exact fin3_ne_add1 i (deg3Nbr_injective M d₀ hdeg h.symm)

end StarNoDec

section StarDec

variable {D : Type} [Fintype D] [DecidableEq D] (M : PolyhedralMap D) (d₀ : D)

theorem deg3Cut_iff_inv (i : Fin 3) :
    deg3Cut M d₀ i = true ↔ M.inv (deg3Prev M d₀ i) = deg3Next M d₀ (i + 1) := by
  simp only [deg3Cut, decide_eq_true_eq, deg3Opp_faceRot]
  exact ⟨fun h ↦ by rw [← h, M.inv_inv], fun h ↦ by rw [← h, M.inv_inv]⟩

theorem deg3Cut_iff_faceSize (hdeg : M.degree (M.vertOf d₀) = 3) (i : Fin 3) :
    deg3Cut M d₀ i = true ↔ M.faceSize (M.faceOf (deg3Dart M d₀ i)) = 3 := by
  have hfr_x := deg3Prev_faceRot M d₀ i
  have hfr_d := deg3Dart_faceRot M d₀ hdeg i
  have hFx := deg3Prev_faceOf M d₀ i
  have hFa := deg3Opp_faceOf M d₀ hdeg i
  constructor
  · intro hci
    have hfa : M.faceRot (deg3Opp M d₀ (i + 1)) = deg3Prev M d₀ i := of_decide_eq_true hci
    have hset : {z : D | M.faceOf z = M.faceOf (deg3Dart M d₀ i)} =
        ({deg3Prev M d₀ i, deg3Dart M d₀ i, deg3Opp M d₀ (i + 1)} : Set D) := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hz
        obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp (M.faceOf_eq_iff.mp hz.symm)
        have h3 : ∀ m : ℕ, (M.faceRot ^ m) (deg3Dart M d₀ i) = deg3Dart M d₀ i ∨
            (M.faceRot ^ m) (deg3Dart M d₀ i) = deg3Opp M d₀ (i + 1) ∨
            (M.faceRot ^ m) (deg3Dart M d₀ i) = deg3Prev M d₀ i := fun m ↦ by
          induction m with
          | zero => left; rfl
          | succ m ih =>
            rw [pow_succ', Perm.mul_apply]
            rcases ih with h | h | h
            · right; left; rw [h, hfr_d]
            · right; right; rw [h, hfa]
            · left; rw [h, hfr_x]
        rcases h3 k with h | h | h
        · right; left; exact hk.symm.trans h
        · right; right; exact hk.symm.trans h
        · left; exact hk.symm.trans h
      · rintro (rfl | rfl | rfl)
        · exact hFx
        · rfl
        · exact hFa
    rw [M.faceSize_def, hset, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
      Set.ncard_singleton]
    · simp [deg3Dart_ne_opp]
    · simp [deg3Dart_ne_prev, deg3Opp_ne_prev M d₀ hdeg, Ne.symm]
  · intro hfs
    simp only [deg3Cut, decide_eq_true_eq]
    have hsub : ({deg3Prev M d₀ i, deg3Dart M d₀ i, deg3Opp M d₀ (i + 1)} : Set D) ⊆
        {z : D | M.faceOf z = M.faceOf (deg3Dart M d₀ i)} := by
      rintro z (rfl | rfl | rfl)
      · exact hFx
      · rfl
      · exact hFa
    have hcard3 :
        ({deg3Prev M d₀ i, deg3Dart M d₀ i, deg3Opp M d₀ (i + 1)} : Set D).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
      · simp [deg3Dart_ne_opp]
      · simp [deg3Dart_ne_prev, deg3Opp_ne_prev M d₀ hdeg, Ne.symm]
    have hEq := Set.eq_of_subset_of_ncard_le hsub (by rw [← M.faceSize_def, hfs, hcard3])
      (Set.toFinite _)
    have hmem : M.faceRot (deg3Opp M d₀ (i + 1)) ∈
        ({deg3Prev M d₀ i, deg3Dart M d₀ i, deg3Opp M d₀ (i + 1)} : Set D) := by
      rw [hEq]; exact (M.faceOf_faceRot _).trans hFa
    rcases hmem with h | h | h
    · exact h
    · exact False.elim (deg3Opp_ne_prev M d₀ hdeg (i + 1) i
        (M.faceRot.injective (h.trans hfr_x.symm)))
    · exact False.elim ((deg3Dart_ne_opp M d₀ i (i + 1)).symm
        (M.faceRot.injective (h.trans hfr_d.symm)))

theorem deg3Cut_iff_adj (hdeg : M.degree (M.vertOf d₀) = 3) (i : Fin 3) :
    deg3Cut M d₀ i = true ↔
      M.graph.Adj (M.vertOf (deg3Opp M d₀ i)) (M.vertOf (deg3Opp M d₀ (i + 1))) := by
  constructor
  · intro hci
    have hinv := (deg3Cut_iff_inv M d₀ i).mp hci
    exact M.graph_adj_iff.mpr
      ⟨fun h ↦ fin3_ne_add1 i (deg3Nbr_injective M d₀ hdeg h), deg3Prev M d₀ i,
        deg3Prev_vertOf M d₀ i, by rw [hinv, deg3Next_vertOf]⟩
  · intro hadj
    obtain ⟨_, e, he1, he2⟩ := M.graph_adj_iff.mp hadj
    have htri := M.degree_three_adj_face_triangle hdeg (deg3Dart_vertOf M d₀ i) he1
      (by rw [deg3Dart_rot M d₀ hdeg i]; exact he2)
    exact (deg3Cut_iff_faceSize M d₀ hdeg i).mpr htri.2

/-- When `12 < Fintype.card D` and `F (i + 1)` is a triangle, the opposite neighbor `u i` is not
incident to the outer face across `x (i + 1)`. -/
theorem deg3Nbr_not_incident_outerFace (h12 : 12 < Fintype.card D)
    (hdeg : M.degree (M.vertOf d₀) = 3) (i : Fin 3) (hci : deg3Cut M d₀ (i + 1) = true) :
    ¬ M.Incident (M.vertOf (deg3Opp M d₀ i)) (M.faceOf (M.inv (deg3Prev M d₀ (i + 1)))) := by
  intro hI
  let d := deg3Dart M d₀
  let a := deg3Opp M d₀
  let x := deg3Prev M d₀
  let y := deg3Next M d₀
  let u := fun j : Fin 3 ↦ M.vertOf (a j)
  let F := fun j : Fin 3 ↦ M.faceOf (d j)
  let G := M.faceOf (M.inv (x (i + 1)))
  have hG_ne_Fi1 : G ≠ F (i + 1) := fun h ↦
    M.dual_no_loops (x (i + 1)) (M.faceOf_eq_iff.mp ((deg3Prev_faceOf M d₀ (i + 1)).trans h.symm))
  have hG_y2 : M.faceOf (y (i + 2)) = G := by
    have hinv := (deg3Cut_iff_inv M d₀ (i + 1)).mp hci
    rw [fin3_add1_add1] at hinv
    exact congrArg M.faceOf hinv.symm
  have hG_u1 : M.Incident (u (i + 1)) G := by
    have := M.incident_vertOf_faceOf_inv (x (i + 1)); rwa [deg3Prev_vertOf] at this
  have hG_u2 : M.Incident (u (i + 2)) G := ⟨y (i + 2), deg3Next_vertOf M d₀ (i + 2), hG_y2⟩
  have hG_ne_Fi : G ≠ F i := fun h ↦
    deg3Nbr_not_incident_oppFace M d₀ hdeg (i + 2) (by
      rw [fin3_add2_add1]; exact (show G = M.faceOf (deg3Dart M d₀ i) from h) ▸ hG_u2)
  have hG_ne_Fi2 : G ≠ F (i + 2) := fun h ↦
    deg3Nbr_not_incident_oppFace M d₀ hdeg (i + 1) (by
      rw [fin3_add1_add1]; exact (show G = M.faceOf (deg3Dart M d₀ (i + 2)) from h) ▸ hG_u1)
  have hFi_ui : M.Incident (u i) (F i) :=
    ⟨x i, deg3Prev_vertOf M d₀ i, deg3Prev_faceOf M d₀ i⟩
  have hFi_u1 : M.Incident (u (i + 1)) (F i) := ⟨a (i + 1), rfl, deg3Opp_faceOf M d₀ hdeg i⟩
  have hFi2_u2 : M.Incident (u (i + 2)) (F (i + 2)) :=
    ⟨x (i + 2), deg3Prev_vertOf M d₀ (i + 2), deg3Prev_faceOf M d₀ (i + 2)⟩
  have hFi2_ui : M.Incident (u i) (F (i + 2)) := by
    have := deg3Opp_faceOf M d₀ hdeg (i + 2); rw [fin3_add2_add1] at this
    exact ⟨a i, rfl, this⟩
  obtain ⟨e₁, he1u, he1v, he1f⟩ := M.exists_shared_edge_of_two_common_verts hG_ne_Fi
    (fun h ↦ fin3_ne_add1 i (deg3Nbr_injective M d₀ hdeg h)) hI hFi_ui hG_u1 hFi_u1
  have hcut_i : deg3Cut M d₀ i = true := (deg3Cut_iff_adj M d₀ hdeg i).mpr
    (M.graph_adj_iff.mpr
      ⟨fun h ↦ fin3_ne_add1 i (deg3Nbr_injective M d₀ hdeg h), e₁, he1u, he1v⟩)
  have he1_eq : e₁ = x i := by
    have htri := M.degree_three_adj_face_triangle hdeg (deg3Dart_vertOf M d₀ i) he1u
      (by rw [deg3Dart_rot M d₀ hdeg i]; exact he1v)
    rw [← htri.1]; apply M.faceRot.injective
    simp only [coe_inv, apply_symm_apply]; exact (deg3Prev_faceRot M d₀ i).symm
  subst he1_eq
  have hG_inv_xi : M.faceOf (M.inv (x i)) = G := by
    rcases he1f with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd ((deg3Prev_faceOf M d₀ i).symm.trans h1) hG_ne_Fi.symm
    · exact h2
  obtain ⟨e₂, he2u, he2v, he2f⟩ := M.exists_shared_edge_of_two_common_verts hG_ne_Fi2
    (fun h ↦ fin3_ne_add2 i (deg3Nbr_injective M d₀ hdeg h.symm)) hG_u2 hFi2_u2 hI hFi2_ui
  have hcut_i2 : deg3Cut M d₀ (i + 2) = true := (deg3Cut_iff_adj M d₀ hdeg (i + 2)).mpr
    (M.graph_adj_iff.mpr
      ⟨fun h ↦ fin3_ne_add2 i (deg3Nbr_injective M d₀ hdeg
          (by rw [fin3_add2_add1] at h; exact h.symm)),
        e₂, he2u, by rw [fin3_add2_add1]; exact he2v⟩)
  have he2_eq : e₂ = x (i + 2) := by
    have htri := M.degree_three_adj_face_triangle hdeg (deg3Dart_vertOf M d₀ (i + 2)) he2u
      (by rw [deg3Dart_rot M d₀ hdeg (i + 2), fin3_add2_add1]; exact he2v)
    rw [← htri.1]; apply M.faceRot.injective
    simp only [Fin.isValue, coe_inv, apply_symm_apply]; exact (deg3Prev_faceRot M d₀ (i + 2)).symm
  subst he2_eq
  have hG_inv_xi2 : M.faceOf (M.inv (x (i + 2))) = G := by
    rcases he2f with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd ((deg3Prev_faceOf M d₀ (i + 2)).symm.trans h1) hG_ne_Fi2.symm
    · exact h2
  have hcut_all : ∀ j : Fin 3, deg3Cut M d₀ j = true := fun j ↦ by
    rcases fin3_cases3 i j with rfl | rfl | rfl <;> assumption
  have hG_y : ∀ j : Fin 3, M.faceOf (y j) = G := fun j ↦ by
    have h1 : M.inv (x (j + 2)) = y j := by
      have := (deg3Cut_iff_inv M d₀ (j + 2)).mp (hcut_all (j + 2))
      rwa [fin3_add2_add1] at this
    rw [← h1]
    rcases fin3_cases3 i (j + 2) with h | h | h
    · rw [h]; exact hG_inv_xi
    · rw [h]
    · rw [h]; exact hG_inv_xi2
  have hrot_y : ∀ j : Fin 3, M.rot (y j) = x j := fun j ↦ by
    have hfr_rx : M.faceRot (M.rot⁻¹ (x j)) = M.inv (x j) := by
      rw [PolyhedralMap.faceRot_def]; simp
    have hG_rx : M.faceOf (M.rot⁻¹ (x j)) = G := by
      rw [← M.faceOf_faceRot (M.rot⁻¹ (x j)), hfr_rx,
        (deg3Cut_iff_inv M d₀ j).mp (hcut_all j)]
      exact hG_y (j + 1)
    have hv_rx : M.vertOf (M.rot⁻¹ (x j)) = u j :=
      (M.vertOf_rot_inv (x j)).trans (deg3Prev_vertOf M d₀ j)
    have hEq : M.rot⁻¹ (x j) = y j := M.same_vert_same_face_eq
      (hv_rx.trans (deg3Next_vertOf M d₀ j).symm) (hG_rx.trans (hG_y j).symm)
    rw [← hEq]; simp
  let S12 : Finset D :=
    Finset.univ.image d ∪ Finset.univ.image a ∪ Finset.univ.image x ∪ Finset.univ.image y
  have hS12_rot : ∀ z ∈ S12, M.rot z ∈ S12 := fun z hz ↦ by
    simp only [S12, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz ⊢
    rcases hz with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · left; left; left; exact ⟨j + 1, (deg3Dart_rot M d₀ hdeg j).symm⟩
    · right; exact ⟨j, rfl⟩
    · left; left; right; exact ⟨j, by simp [a, x, deg3Prev]⟩
    · left; right; exact ⟨j, (hrot_y j).symm⟩
  have hS12_inv : ∀ z ∈ S12, M.inv z ∈ S12 := fun z hz ↦ by
    simp only [S12, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz ⊢
    rcases hz with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · left; left; right; exact ⟨j, rfl⟩
    · left; left; left; exact ⟨j, by simp [d, a, deg3Opp]⟩
    · right; exact ⟨j + 1, ((deg3Cut_iff_inv M d₀ j).mp (hcut_all j)).symm⟩
    · left; right
      have hinv := (deg3Cut_iff_inv M d₀ (j + 2)).mp (hcut_all (j + 2))
      rw [fin3_add2_add1] at hinv
      exact ⟨j + 2, by
        change deg3Prev M d₀ (j + 2) = M.inv (deg3Next M d₀ j)
        rw [← hinv, M.inv_inv]⟩
  have hS12_all : ∀ z : D, z ∈ S12 := fun z ↦ by
    obtain ⟨⟨g, hg⟩, hgz⟩ := M.pretransitive.exists_smul_eq d₀ z
    have hd0_mem : d₀ ∈ S12 := by
      simp only [S12, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      left; left; left; exact ⟨0, rfl⟩
    have hpres : ∀ p ∈ Subgroup.closure ({M.rot, M.inv} : Set (Perm D)),
        ∀ w ∈ S12, p w ∈ S12 := fun p hp ↦ by
      refine Subgroup.closure_induction (p := fun q _ ↦ ∀ w ∈ S12, q w ∈ S12) ?_ ?_ ?_ ?_ hp
      · rintro q (rfl | rfl) w hw
        · exact hS12_rot w hw
        · exact hS12_inv w hw
      · intro w hw; exact hw
      · intro q₁ q₂ _ _ h₁ h₂ w hw; exact h₁ _ (h₂ w hw)
      · intro q _ hq w hw
        have hbij : Function.Bijective (fun s : S12 ↦ (⟨q s.val, hq s.val s.property⟩ : S12)) :=
          Finite.injective_iff_bijective.mp fun s₁ s₂ hEq ↦
            Subtype.ext (q.injective (congrArg Subtype.val hEq))
        obtain ⟨⟨w', hw'⟩, hEq⟩ := hbij.2 ⟨w, hw⟩
        have hqw : q w' = w := congrArg Subtype.val hEq
        rw [← hqw]; simp [hw']
    have hgz' : g d₀ = z := hgz
    rw [← hgz']; exact hpres g hg d₀ hd0_mem
  have hcard_le : Fintype.card D ≤ 12 := by
    calc Fintype.card D = (Finset.univ : Finset D).card := rfl
      _ ≤ S12.card := Finset.card_le_card fun z _ ↦ hS12_all z
      _ ≤ (Finset.univ.image d ∪ Finset.univ.image a ∪ Finset.univ.image x).card +
            (Finset.univ.image y).card := Finset.card_union_le _ _
      _ ≤ (Finset.univ.image d ∪ Finset.univ.image a).card + (Finset.univ.image x).card +
            (Finset.univ.image y).card := by gcongr; exact Finset.card_union_le _ _
      _ ≤ (Finset.univ.image d).card + (Finset.univ.image a).card +
            (Finset.univ.image x).card + (Finset.univ.image y).card := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ 3 + 3 + 3 + 3 := by gcongr <;> exact Finset.card_image_le
      _ = 12 := by norm_num
  omega

/-! ### 4. Properties of `deg3Keep`, `deg3InvFun`, `deg3RotFun`, and `deg3VertVal` -/

theorem deg3Keep_prev (hdeg : M.degree (M.vertOf d₀) = 3) (i : Fin 3) :
    deg3Keep M d₀ (deg3Prev M d₀ i) := fun j _ ↦
  ⟨(deg3Dart_ne_prev M d₀ j i).symm, (deg3Opp_ne_prev M d₀ hdeg (j + 1) i).symm⟩

theorem deg3Keep_next (hdeg : M.degree (M.vertOf d₀) = 3) (i : Fin 3) :
    deg3Keep M d₀ (deg3Next M d₀ i) := fun j _ ↦
  ⟨(deg3Dart_ne_next M d₀ j i).symm, (deg3Opp_ne_next M d₀ hdeg (j + 1) i).symm⟩

theorem deg3Keep_dart (hdeg : M.degree (M.vertOf d₀) = 3) (i : Fin 3)
    (hci : deg3Cut M d₀ i = false) : deg3Keep M d₀ (deg3Dart M d₀ i) := fun j hcj ↦
  ⟨fun h ↦ by have := deg3Dart_injective M d₀ hdeg h; subst this; simp [hci] at hcj,
    deg3Dart_ne_opp M d₀ i (j + 1)⟩

theorem deg3Keep_opp (hdeg : M.degree (M.vertOf d₀) = 3) (i : Fin 3)
    (hci : deg3Cut M d₀ i = false) : deg3Keep M d₀ (deg3Opp M d₀ (i + 1)) := fun j hcj ↦
  ⟨(deg3Dart_ne_opp M d₀ j (i + 1)).symm, fun h ↦ by
    have : i + 1 = j + 1 := deg3Opp_injective M d₀ hdeg h
    have hij : i = j := by
      have := congrArg (· + 2) this; rwa [fin3_add1_add2, fin3_add1_add2] at this
    subst hij; simp [hci] at hcj⟩

theorem deg3Keep_other (e : D)
    (ho : ∀ i : Fin 3, e ≠ deg3Dart M d₀ i ∧ e ≠ deg3Opp M d₀ i) :
    deg3Keep M d₀ e := fun j _ ↦ ⟨(ho j).1, (ho (j + 1)).2⟩

theorem deg3InvFun_dart (hdeg : M.degree (M.vertOf d₀) = 3) (i : Fin 3) :
    deg3InvFun M d₀ (deg3Dart M d₀ i) = deg3Opp M d₀ (i + 1) := by
  have hinj := deg3Dart_injective M d₀ hdeg
  fin_cases i <;> simp [deg3InvFun, hinj.ne]

theorem deg3InvFun_opp (hdeg : M.degree (M.vertOf d₀) = 3) (i : Fin 3) :
    deg3InvFun M d₀ (deg3Opp M d₀ (i + 1)) = deg3Dart M d₀ i := by
  have hinj := deg3Opp_injective M d₀ hdeg
  fin_cases i <;> simp [deg3InvFun, deg3Dart_ne_opp, Ne.symm, hinj.ne]

theorem deg3InvFun_other (e : D)
    (ho : ∀ i : Fin 3, e ≠ deg3Dart M d₀ i ∧ e ≠ deg3Opp M d₀ i) :
    deg3InvFun M d₀ e = M.inv e := by
  simp [deg3InvFun, (ho 0).1, (ho 1).1, (ho 2).1, (ho 0).2, (ho 1).2, (ho 2).2]

theorem deg3InvFun_involutive (hdeg : M.degree (M.vertOf d₀) = 3) :
    Function.Involutive (deg3InvFun M d₀) := fun e ↦ by
  by_cases hd : ∃ i : Fin 3, e = deg3Dart M d₀ i
  · rcases hd with ⟨i, rfl⟩; rw [deg3InvFun_dart M d₀ hdeg, deg3InvFun_opp M d₀ hdeg]
  · by_cases ha : ∃ i : Fin 3, e = deg3Opp M d₀ (i + 1)
    · rcases ha with ⟨i, rfl⟩; rw [deg3InvFun_opp M d₀ hdeg, deg3InvFun_dart M d₀ hdeg]
    · have ho : ∀ i : Fin 3, e ≠ deg3Dart M d₀ i ∧ e ≠ deg3Opp M d₀ i := fun i ↦
        ⟨fun h ↦ hd ⟨i, h⟩, fun h ↦ ha ⟨i + 2, by rwa [fin3_add2_add1]⟩⟩
      have ho_inv : ∀ i : Fin 3,
          M.inv e ≠ deg3Dart M d₀ i ∧ M.inv e ≠ deg3Opp M d₀ i := fun i ↦
        ⟨fun h ↦ (ho i).2 (by rw [← M.inv_inv e, h]; rfl),
         fun h ↦ (ho i).1 (by rw [← M.inv_inv e, h, deg3Opp, M.inv_inv])⟩
      rw [deg3InvFun_other M d₀ e ho, deg3InvFun_other M d₀ (M.inv e) ho_inv, M.inv_inv]

theorem deg3InvFun_ne_self (hdeg : M.degree (M.vertOf d₀) = 3) (e : D) :
    deg3InvFun M d₀ e ≠ e := by
  by_cases hd : ∃ i : Fin 3, e = deg3Dart M d₀ i
  · rcases hd with ⟨i, rfl⟩
    rw [deg3InvFun_dart M d₀ hdeg]; exact (deg3Dart_ne_opp M d₀ i _).symm
  · by_cases ha : ∃ i : Fin 3, e = deg3Opp M d₀ (i + 1)
    · rcases ha with ⟨i, rfl⟩
      rw [deg3InvFun_opp M d₀ hdeg]; exact deg3Dart_ne_opp M d₀ i _
    · have ho : ∀ i : Fin 3, e ≠ deg3Dart M d₀ i ∧ e ≠ deg3Opp M d₀ i := fun i ↦
        ⟨fun h ↦ hd ⟨i, h⟩, fun h ↦ ha ⟨i + 2, by rwa [fin3_add2_add1]⟩⟩
      rw [deg3InvFun_other M d₀ e ho]; exact M.inv_ne_self e

theorem deg3InvFun_keep (hdeg : M.degree (M.vertOf d₀) = 3) {e : D} (he : deg3Keep M d₀ e) :
    deg3Keep M d₀ (deg3InvFun M d₀ e) := by
  by_cases hd : ∃ i : Fin 3, e = deg3Dart M d₀ i
  · rcases hd with ⟨i, rfl⟩; rw [deg3InvFun_dart M d₀ hdeg]
    cases hci : deg3Cut M d₀ i
    · exact deg3Keep_opp M d₀ hdeg i hci
    · exact absurd rfl (he i hci).1
  · by_cases ha : ∃ i : Fin 3, e = deg3Opp M d₀ (i + 1)
    · rcases ha with ⟨i, rfl⟩; rw [deg3InvFun_opp M d₀ hdeg]
      cases hci : deg3Cut M d₀ i
      · exact deg3Keep_dart M d₀ hdeg i hci
      · exact absurd rfl (he i hci).2
    · have ho : ∀ i : Fin 3, e ≠ deg3Dart M d₀ i ∧ e ≠ deg3Opp M d₀ i := fun i ↦
        ⟨fun h ↦ hd ⟨i, h⟩, fun h ↦ ha ⟨i + 2, by rwa [fin3_add2_add1]⟩⟩
      have ho_inv : ∀ i : Fin 3,
          M.inv e ≠ deg3Dart M d₀ i ∧ M.inv e ≠ deg3Opp M d₀ i := fun i ↦
        ⟨fun h ↦ (ho i).2 (by rw [← M.inv_inv e, h]; rfl),
         fun h ↦ (ho i).1 (by rw [← M.inv_inv e, h, deg3Opp, M.inv_inv])⟩
      rw [deg3InvFun_other M d₀ e ho]; exact deg3Keep_other M d₀ (M.inv e) ho_inv

theorem deg3RotFun_prev (hdeg : M.degree (M.vertOf d₀) = 3) (i : Fin 3) :
    deg3RotFun M d₀ (deg3Prev M d₀ i) =
      if deg3Cut M d₀ i = false then deg3Dart M d₀ i
      else if deg3Cut M d₀ (i + 2) = false then deg3Opp M d₀ i else deg3Next M d₀ i := by
  have hinj := deg3Prev_injective M d₀ hdeg
  fin_cases i <;> simp [deg3RotFun, hinj.ne]

theorem deg3RotFun_dart (hdeg : M.degree (M.vertOf d₀) = 3) (i : Fin 3) :
    deg3RotFun M d₀ (deg3Dart M d₀ i) =
      if deg3Cut M d₀ (i + 2) = false then deg3Opp M d₀ i else deg3Next M d₀ i := by
  have hinj := deg3Dart_injective M d₀ hdeg
  fin_cases i <;> simp [deg3RotFun, deg3Dart_ne_prev, Ne.symm, hinj.ne]

theorem deg3RotFun_opp (hdeg : M.degree (M.vertOf d₀) = 3) (i : Fin 3) :
    deg3RotFun M d₀ (deg3Opp M d₀ i) = deg3Next M d₀ i := by
  have hinj := deg3Opp_injective M d₀ hdeg
  fin_cases i <;>
    simp [deg3RotFun, deg3Opp_ne_prev M d₀ hdeg, deg3Dart_ne_opp, Ne.symm, hinj.ne]

theorem deg3RotFun_other (e : D)
    (ho : ∀ i : Fin 3,
      e ≠ deg3Prev M d₀ i ∧ e ≠ deg3Dart M d₀ i ∧ e ≠ deg3Opp M d₀ i) :
    deg3RotFun M d₀ e = M.rot e := by
  simp [deg3RotFun, (ho 0).1, (ho 1).1, (ho 2).1, (ho 0).2.1, (ho 1).2.1, (ho 2).2.1,
    (ho 0).2.2, (ho 1).2.2, (ho 2).2.2]

theorem deg3RotInvFun_next (hdeg : M.degree (M.vertOf d₀) = 3) (i : Fin 3) :
    deg3RotInvFun M d₀ (deg3Next M d₀ i) =
      if deg3Cut M d₀ (i + 2) = false then deg3Opp M d₀ i
      else if deg3Cut M d₀ i = false then deg3Dart M d₀ i else deg3Prev M d₀ i := by
  have hinj := deg3Next_injective M d₀ hdeg
  fin_cases i <;> simp [deg3RotInvFun, hinj.ne]

theorem deg3RotInvFun_opp (hdeg : M.degree (M.vertOf d₀) = 3) (i : Fin 3) :
    deg3RotInvFun M d₀ (deg3Opp M d₀ i) =
      if deg3Cut M d₀ i = false then deg3Dart M d₀ i else deg3Prev M d₀ i := by
  have hinj := deg3Opp_injective M d₀ hdeg
  fin_cases i <;> simp [deg3RotInvFun, deg3Opp_ne_next M d₀ hdeg, Ne.symm, hinj.ne]

theorem deg3RotInvFun_dart (hdeg : M.degree (M.vertOf d₀) = 3) (i : Fin 3) :
    deg3RotInvFun M d₀ (deg3Dart M d₀ i) = deg3Prev M d₀ i := by
  have hinj := deg3Dart_injective M d₀ hdeg
  fin_cases i <;> simp [deg3RotInvFun, deg3Dart_ne_next, deg3Dart_ne_opp, hinj.ne]

theorem deg3RotInvFun_other (e : D)
    (ho : ∀ i : Fin 3,
      e ≠ deg3Next M d₀ i ∧ e ≠ deg3Opp M d₀ i ∧ e ≠ deg3Dart M d₀ i) :
    deg3RotInvFun M d₀ e = M.rot⁻¹ e := by
  simp [deg3RotInvFun, (ho 0).1, (ho 1).1, (ho 2).1, (ho 0).2.1, (ho 1).2.1, (ho 2).2.1,
    (ho 0).2.2, (ho 1).2.2, (ho 2).2.2]

theorem deg3RotFun_keep (hdeg : M.degree (M.vertOf d₀) = 3) (e : D) :
    deg3Keep M d₀ (deg3RotFun M d₀ e) := by
  by_cases hx : ∃ i : Fin 3, e = deg3Prev M d₀ i
  · rcases hx with ⟨i, rfl⟩; rw [deg3RotFun_prev M d₀ hdeg]
    split_ifs with h1 h2
    · exact deg3Keep_dart M d₀ hdeg i h1
    · have := deg3Keep_opp M d₀ hdeg (i + 2) h2; rwa [fin3_add2_add1] at this
    · exact deg3Keep_next M d₀ hdeg i
  · by_cases hd : ∃ i : Fin 3, e = deg3Dart M d₀ i
    · rcases hd with ⟨i, rfl⟩; rw [deg3RotFun_dart M d₀ hdeg]
      split_ifs with h2
      · have := deg3Keep_opp M d₀ hdeg (i + 2) h2; rwa [fin3_add2_add1] at this
      · exact deg3Keep_next M d₀ hdeg i
    · by_cases ha : ∃ i : Fin 3, e = deg3Opp M d₀ i
      · rcases ha with ⟨i, rfl⟩
        rw [deg3RotFun_opp M d₀ hdeg]; exact deg3Keep_next M d₀ hdeg i
      · have ho : ∀ i : Fin 3,
            e ≠ deg3Prev M d₀ i ∧ e ≠ deg3Dart M d₀ i ∧ e ≠ deg3Opp M d₀ i :=
          fun i ↦ ⟨fun h ↦ hx ⟨i, h⟩, fun h ↦ hd ⟨i, h⟩, fun h ↦ ha ⟨i, h⟩⟩
        rw [deg3RotFun_other M d₀ e ho]
        refine deg3Keep_other M d₀ (M.rot e) fun i ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · exact (ho (i + 2)).2.1 (M.rot.injective
            (h.trans (by rw [deg3Dart_rot M d₀ hdeg, fin3_add2_add1])))
        · exact (ho i).1 (M.rot.injective (by rw [h]; simp [deg3Prev]))

theorem deg3RotInvFun_keep (hdeg : M.degree (M.vertOf d₀) = 3) (e : D) :
    deg3Keep M d₀ (deg3RotInvFun M d₀ e) := by
  by_cases hy : ∃ i : Fin 3, e = deg3Next M d₀ i
  · rcases hy with ⟨i, rfl⟩; rw [deg3RotInvFun_next M d₀ hdeg]
    split_ifs with h2 h1
    · have := deg3Keep_opp M d₀ hdeg (i + 2) h2; rwa [fin3_add2_add1] at this
    · exact deg3Keep_dart M d₀ hdeg i h1
    · exact deg3Keep_prev M d₀ hdeg i
  · by_cases ha : ∃ i : Fin 3, e = deg3Opp M d₀ i
    · rcases ha with ⟨i, rfl⟩; rw [deg3RotInvFun_opp M d₀ hdeg]
      split_ifs with h1
      · exact deg3Keep_dart M d₀ hdeg i h1
      · exact deg3Keep_prev M d₀ hdeg i
    · by_cases hd : ∃ i : Fin 3, e = deg3Dart M d₀ i
      · rcases hd with ⟨i, rfl⟩
        rw [deg3RotInvFun_dart M d₀ hdeg]; exact deg3Keep_prev M d₀ hdeg i
      · have ho : ∀ i : Fin 3,
            e ≠ deg3Next M d₀ i ∧ e ≠ deg3Opp M d₀ i ∧ e ≠ deg3Dart M d₀ i :=
          fun i ↦ ⟨fun h ↦ hy ⟨i, h⟩, fun h ↦ ha ⟨i, h⟩, fun h ↦ hd ⟨i, h⟩⟩
        rw [deg3RotInvFun_other M d₀ e ho]
        refine deg3Keep_other M d₀ (M.rot⁻¹ e) fun i ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · exact (ho (i + 1)).2.2 (M.rot⁻¹.injective
            (h.trans (by rw [deg3Dart_rot_inv M d₀ hdeg, fin3_add1_add2])))
        · exact (ho i).1 (M.rot⁻¹.injective (by rw [h]; simp [deg3Next]))

theorem deg3RotFun_left_inv (hdeg : M.degree (M.vertOf d₀) = 3) {e : D} (he : deg3Keep M d₀ e) :
    deg3RotInvFun M d₀ (deg3RotFun M d₀ e) = e := by
  by_cases hx : ∃ i : Fin 3, e = deg3Prev M d₀ i
  · rcases hx with ⟨i, rfl⟩; rw [deg3RotFun_prev M d₀ hdeg]
    cases h1 : deg3Cut M d₀ i <;> cases h2 : deg3Cut M d₀ (i + 2) <;>
      simp [deg3RotInvFun_dart M d₀ hdeg, deg3RotInvFun_opp M d₀ hdeg,
        deg3RotInvFun_next M d₀ hdeg, h1, h2]
  · by_cases hd : ∃ i : Fin 3, e = deg3Dart M d₀ i
    · rcases hd with ⟨i, rfl⟩; rw [deg3RotFun_dart M d₀ hdeg]
      have h1 : deg3Cut M d₀ i = false := by
        cases hci : deg3Cut M d₀ i
        · rfl
        · exact absurd rfl (he i hci).1
      cases h2 : deg3Cut M d₀ (i + 2) <;>
        simp [deg3RotInvFun_opp M d₀ hdeg, deg3RotInvFun_next M d₀ hdeg, h1, h2]
    · by_cases ha : ∃ i : Fin 3, e = deg3Opp M d₀ i
      · rcases ha with ⟨i, rfl⟩
        rw [deg3RotFun_opp M d₀ hdeg, deg3RotInvFun_next M d₀ hdeg]
        have h2 : deg3Cut M d₀ (i + 2) = false := by
          cases hc2 : deg3Cut M d₀ (i + 2)
          · rfl
          · have := (he (i + 2) hc2).2; rw [fin3_add2_add1] at this; exact absurd rfl this
        simp [h2]
      · have ho : ∀ i : Fin 3,
            e ≠ deg3Prev M d₀ i ∧ e ≠ deg3Dart M d₀ i ∧ e ≠ deg3Opp M d₀ i :=
          fun i ↦ ⟨fun h ↦ hx ⟨i, h⟩, fun h ↦ hd ⟨i, h⟩, fun h ↦ ha ⟨i, h⟩⟩
        rw [deg3RotFun_other M d₀ e ho, deg3RotInvFun_other M d₀ (M.rot e)]
        · simp
        · intro i
          refine ⟨fun h ↦ (ho i).2.2 (M.rot.injective h),
            fun h ↦ (ho i).1 (M.rot.injective (by rw [h]; simp [deg3Prev])),
            fun h ↦ (ho (i + 2)).2.1 (M.rot.injective
              (h.trans (by rw [deg3Dart_rot M d₀ hdeg, fin3_add2_add1])))⟩

theorem deg3RotFun_right_inv (hdeg : M.degree (M.vertOf d₀) = 3) {e : D}
    (he : deg3Keep M d₀ e) :
    deg3RotFun M d₀ (deg3RotInvFun M d₀ e) = e := by
  by_cases hy : ∃ i : Fin 3, e = deg3Next M d₀ i
  · rcases hy with ⟨i, rfl⟩; rw [deg3RotInvFun_next M d₀ hdeg]
    cases h1 : deg3Cut M d₀ i <;> cases h2 : deg3Cut M d₀ (i + 2) <;>
      simp [deg3RotFun_prev M d₀ hdeg, deg3RotFun_dart M d₀ hdeg,
        deg3RotFun_opp M d₀ hdeg, h1, h2]
  · by_cases ha : ∃ i : Fin 3, e = deg3Opp M d₀ i
    · rcases ha with ⟨i, rfl⟩; rw [deg3RotInvFun_opp M d₀ hdeg]
      have h2 : deg3Cut M d₀ (i + 2) = false := by
        cases hc2 : deg3Cut M d₀ (i + 2)
        · rfl
        · have := (he (i + 2) hc2).2; rw [fin3_add2_add1] at this; exact absurd rfl this
      cases h1 : deg3Cut M d₀ i <;>
        simp [deg3RotFun_prev M d₀ hdeg, deg3RotFun_dart M d₀ hdeg, h1, h2]
    · by_cases hd : ∃ i : Fin 3, e = deg3Dart M d₀ i
      · rcases hd with ⟨i, rfl⟩
        rw [deg3RotInvFun_dart M d₀ hdeg, deg3RotFun_prev M d₀ hdeg]
        have h1 : deg3Cut M d₀ i = false := by
          cases hci : deg3Cut M d₀ i
          · rfl
          · exact absurd rfl (he i hci).1
        simp [h1]
      · have ho : ∀ i : Fin 3,
            e ≠ deg3Next M d₀ i ∧ e ≠ deg3Opp M d₀ i ∧ e ≠ deg3Dart M d₀ i :=
          fun i ↦ ⟨fun h ↦ hy ⟨i, h⟩, fun h ↦ ha ⟨i, h⟩, fun h ↦ hd ⟨i, h⟩⟩
        rw [deg3RotInvFun_other M d₀ e ho, deg3RotFun_other M d₀ (M.rot⁻¹ e)]
        · simp
        · intro i
          refine ⟨fun h ↦ (ho i).2.1 (M.rot⁻¹.injective h),
            fun h ↦ (ho (i + 1)).2.2 (M.rot⁻¹.injective
              (h.trans (by rw [deg3Dart_rot_inv M d₀ hdeg, fin3_add1_add2]))),
            fun h ↦ (ho i).1 (M.rot⁻¹.injective (by rw [h]; simp [deg3Next]))⟩

/-- The dart-reuse involution on the kept dart subtype `{e : D // deg3Keep M d₀ e}`. -/
def deg3Inv (hdeg : M.degree (M.vertOf d₀) = 3) : Perm {e : D // deg3Keep M d₀ e} where
  toFun e := ⟨deg3InvFun M d₀ e.val, deg3InvFun_keep M d₀ hdeg e.property⟩
  invFun e := ⟨deg3InvFun M d₀ e.val, deg3InvFun_keep M d₀ hdeg e.property⟩
  left_inv e := Subtype.ext (deg3InvFun_involutive M d₀ hdeg e.val)
  right_inv e := Subtype.ext (deg3InvFun_involutive M d₀ hdeg e.val)

/-- The dart-reuse vertex rotation on the kept dart subtype `{e : D // deg3Keep M d₀ e}`. -/
def deg3Rot (hdeg : M.degree (M.vertOf d₀) = 3) : Perm {e : D // deg3Keep M d₀ e} where
  toFun e := ⟨deg3RotFun M d₀ e.val, deg3RotFun_keep M d₀ hdeg e.val⟩
  invFun e := ⟨deg3RotInvFun M d₀ e.val, deg3RotInvFun_keep M d₀ hdeg e.val⟩
  left_inv e := Subtype.ext (deg3RotFun_left_inv M d₀ hdeg e.property)
  right_inv e := Subtype.ext (deg3RotFun_right_inv M d₀ hdeg e.property)

@[simp]
theorem deg3Inv_val (hdeg : M.degree (M.vertOf d₀) = 3) (e : {e : D // deg3Keep M d₀ e}) :
    (deg3Inv M d₀ hdeg e).val = deg3InvFun M d₀ e.val := rfl

@[simp]
theorem deg3Rot_val (hdeg : M.degree (M.vertOf d₀) = 3) (e : {e : D // deg3Keep M d₀ e}) :
    (deg3Rot M d₀ hdeg e).val = deg3RotFun M d₀ e.val := rfl

/-- The `i`-th triangle dart `t i` of the new triangular face `w` in the reduced map. -/
def deg3TriDart (hdeg : M.degree (M.vertOf d₀) = 3) (i : Fin 3) :
    {e : D // deg3Keep M d₀ e} :=
  if h : deg3Cut M d₀ i = false then ⟨deg3Dart M d₀ i, deg3Keep_dart M d₀ hdeg i h⟩
  else ⟨deg3Prev M d₀ i, deg3Keep_prev M d₀ hdeg i⟩

/-! ### 5. Vertex Orbits, Simplicity, and 3-Connectivity of `(deg3Rot, deg3Inv)` -/

theorem deg3VertVal_dart (hdeg : M.degree (M.vertOf d₀) = 3) (i : Fin 3) :
    deg3VertVal M d₀ (deg3Dart M d₀ i) = M.vertOf (deg3Opp M d₀ i) := by
  have hinj := deg3Dart_injective M d₀ hdeg
  fin_cases i <;> simp [deg3VertVal, hinj.ne]

theorem deg3VertVal_nd (e : D) (h : ∀ i : Fin 3, e ≠ deg3Dart M d₀ i) :
    deg3VertVal M d₀ e = M.vertOf e := by
  simp [deg3VertVal, h 0, h 1, h 2]

theorem deg3VertVal_ne_center (hdeg : M.degree (M.vertOf d₀) = 3) (e : D) :
    deg3VertVal M d₀ e ≠ M.vertOf d₀ := by
  by_cases hd : ∃ i : Fin 3, e = deg3Dart M d₀ i
  · rcases hd with ⟨i, rfl⟩
    rw [deg3VertVal_dart M d₀ hdeg]; exact deg3Nbr_ne_center M d₀ i
  · have hnd : ∀ i : Fin 3, e ≠ deg3Dart M d₀ i := fun i h ↦ hd ⟨i, h⟩
    rw [deg3VertVal_nd M d₀ e hnd]; intro hv; exact hd ((vertOf_eq_deg3_iff M d₀ hdeg e).mp hv)

/-- Equivalence between vertex orbits of `deg3Rot` and `{z : M.Vert // z ≠ M.vertOf d₀}`. -/
noncomputable def deg3VertEquiv (hdeg : M.degree (M.vertOf d₀) = 3) :
    dartVert (deg3Rot M d₀ hdeg) ≃ {z : M.Vert // z ≠ M.vertOf d₀} :=
  let rot' := deg3Rot M d₀ hdeg
  let πV : {e : D // deg3Keep M d₀ e} → {z : M.Vert // z ≠ M.vertOf d₀} :=
    fun e ↦ ⟨deg3VertVal M d₀ e.val, deg3VertVal_ne_center M d₀ hdeg e.val⟩
  have hπV_rot : ∀ e, πV (rot' e) = πV e := fun e ↦ by
    apply Subtype.ext; change deg3VertVal M d₀ (deg3RotFun M d₀ e.val) = deg3VertVal M d₀ e.val
    by_cases hx : ∃ i : Fin 3, e.val = deg3Prev M d₀ i
    · rcases hx with ⟨i, hi⟩
      rw [hi, deg3RotFun_prev M d₀ hdeg,
        deg3VertVal_nd M d₀ _ (fun j ↦ (deg3Dart_ne_prev M d₀ j i).symm), deg3Prev_vertOf]
      split_ifs
      · exact deg3VertVal_dart M d₀ hdeg i
      · rw [deg3VertVal_nd M d₀ _ (fun j ↦ (deg3Dart_ne_opp M d₀ j i).symm)]
      · rw [deg3VertVal_nd M d₀ _ (fun j ↦ (deg3Dart_ne_next M d₀ j i).symm),
          deg3Next_vertOf]
    · by_cases hd : ∃ i : Fin 3, e.val = deg3Dart M d₀ i
      · rcases hd with ⟨i, hi⟩
        rw [hi, deg3RotFun_dart M d₀ hdeg, deg3VertVal_dart M d₀ hdeg]
        split_ifs
        · rw [deg3VertVal_nd M d₀ _ (fun j ↦ (deg3Dart_ne_opp M d₀ j i).symm)]
        · rw [deg3VertVal_nd M d₀ _ (fun j ↦ (deg3Dart_ne_next M d₀ j i).symm),
            deg3Next_vertOf]
      · by_cases ha : ∃ i : Fin 3, e.val = deg3Opp M d₀ i
        · rcases ha with ⟨i, hi⟩
          rw [hi, deg3RotFun_opp M d₀ hdeg,
            deg3VertVal_nd M d₀ _ (fun j ↦ (deg3Dart_ne_next M d₀ j i).symm), deg3Next_vertOf,
            deg3VertVal_nd M d₀ _ (fun j ↦ (deg3Dart_ne_opp M d₀ j i).symm)]
        · have ho : ∀ i : Fin 3, e.val ≠ deg3Prev M d₀ i ∧ e.val ≠ deg3Dart M d₀ i ∧
              e.val ≠ deg3Opp M d₀ i := fun i ↦
            ⟨fun h ↦ hx ⟨i, h⟩, fun h ↦ hd ⟨i, h⟩, fun h ↦ ha ⟨i, h⟩⟩
          rw [deg3RotFun_other M d₀ e.val ho, deg3VertVal_nd M d₀ (M.rot e.val), M.vertOf_rot,
            deg3VertVal_nd M d₀ e.val (fun i ↦ (ho i).2.1)]
          intro i h; exact (ho (i + 2)).2.1 (M.rot.injective
            (h.trans (by rw [deg3Dart_rot M d₀ hdeg, fin3_add2_add1])))
  have hπV_surj : Function.Surjective πV := fun ⟨z, hzv⟩ ↦ by
    obtain ⟨e, he⟩ := Quotient.exists_rep z
    have he' : M.vertOf e = z := he
    have hnd : ∀ i : Fin 3, e ≠ deg3Dart M d₀ i := fun i h ↦
      hzv (by rw [← he', h, deg3Dart_vertOf])
    by_cases ha : ∃ i : Fin 3, e = deg3Opp M d₀ i
    · rcases ha with ⟨i, rfl⟩
      refine ⟨⟨deg3Next M d₀ i, deg3Keep_next M d₀ hdeg i⟩, Subtype.ext ?_⟩
      change deg3VertVal M d₀ (deg3Next M d₀ i) = z
      rw [deg3VertVal_nd M d₀ _ (fun j ↦ (deg3Dart_ne_next M d₀ j i).symm), deg3Next_vertOf]
      exact he'
    · have ho : ∀ i : Fin 3, e ≠ deg3Dart M d₀ i ∧ e ≠ deg3Opp M d₀ i :=
        fun i ↦ ⟨hnd i, fun h ↦ ha ⟨i, h⟩⟩
      refine ⟨⟨e, deg3Keep_other M d₀ e ho⟩, Subtype.ext ?_⟩
      change deg3VertVal M d₀ e = z; rw [deg3VertVal_nd M d₀ e hnd]; exact he'
  have hπV_fib : ∀ e₁ e₂, πV e₁ = πV e₂ → rot'.SameCycle e₁ e₂ := by
    have hreach_y : ∀ (i : Fin 3) (e : {e : D // deg3Keep M d₀ e}),
        deg3VertVal M d₀ e.val = M.vertOf (deg3Opp M d₀ i) →
        rot'.SameCycle e ⟨deg3Next M d₀ i, deg3Keep_next M d₀ hdeg i⟩ := fun i e he ↦ by
      by_cases hx : e.val = deg3Prev M d₀ i
      · have h1 : rot'.SameCycle e (rot' e) := ⟨1, rfl⟩
        have h2 : rot'.SameCycle (rot' e) (rot' (rot' e)) := ⟨1, rfl⟩
        have h3 : rot'.SameCycle (rot' (rot' e)) (rot' (rot' (rot' e))) := ⟨1, rfl⟩
        cases hc1 : deg3Cut M d₀ i <;> cases hc2 : deg3Cut M d₀ (i + 2)
        · have hre : (rot' e).val = deg3Dart M d₀ i := by
            change deg3RotFun M d₀ e.val = _; rw [hx, deg3RotFun_prev M d₀ hdeg]; simp [hc1]
          have hr2 : (rot' (rot' e)).val = deg3Opp M d₀ i := by
            change deg3RotFun M d₀ (rot' e).val = _
            rw [hre, deg3RotFun_dart M d₀ hdeg]; simp [hc2]
          have hr3 : rot' (rot' (rot' e)) = ⟨deg3Next M d₀ i, deg3Keep_next M d₀ hdeg i⟩ :=
            Subtype.ext (by
              change deg3RotFun M d₀ (rot' (rot' e)).val = _; rw [hr2, deg3RotFun_opp M d₀ hdeg])
          exact (h1.trans h2).trans (hr3 ▸ h3)
        · have hre : (rot' e).val = deg3Dart M d₀ i := by
            change deg3RotFun M d₀ e.val = _; rw [hx, deg3RotFun_prev M d₀ hdeg]; simp [hc1]
          have hr2 : rot' (rot' e) = ⟨deg3Next M d₀ i, deg3Keep_next M d₀ hdeg i⟩ :=
            Subtype.ext (by
              change deg3RotFun M d₀ (rot' e).val = _
              rw [hre, deg3RotFun_dart M d₀ hdeg]; simp [hc2])
          exact h1.trans (hr2 ▸ h2)
        · have hre : (rot' e).val = deg3Opp M d₀ i := by
            change deg3RotFun M d₀ e.val = _; rw [hx, deg3RotFun_prev M d₀ hdeg]; simp [hc1, hc2]
          have hr2 : rot' (rot' e) = ⟨deg3Next M d₀ i, deg3Keep_next M d₀ hdeg i⟩ :=
            Subtype.ext (by
              change deg3RotFun M d₀ (rot' e).val = _; rw [hre, deg3RotFun_opp M d₀ hdeg])
          exact h1.trans (hr2 ▸ h2)
        · have hr1 : rot' e = ⟨deg3Next M d₀ i, deg3Keep_next M d₀ hdeg i⟩ :=
            Subtype.ext (by
              change deg3RotFun M d₀ e.val = _
              rw [hx, deg3RotFun_prev M d₀ hdeg]; simp [hc1, hc2])
          exact hr1 ▸ h1
      · by_cases hd : e.val = deg3Dart M d₀ i
        · have h1 : rot'.SameCycle e (rot' e) := ⟨1, rfl⟩
          have h2 : rot'.SameCycle (rot' e) (rot' (rot' e)) := ⟨1, rfl⟩
          cases hc2 : deg3Cut M d₀ (i + 2)
          · have hre : (rot' e).val = deg3Opp M d₀ i := by
              change deg3RotFun M d₀ e.val = _; rw [hd, deg3RotFun_dart M d₀ hdeg]; simp [hc2]
            have hr2 : rot' (rot' e) = ⟨deg3Next M d₀ i, deg3Keep_next M d₀ hdeg i⟩ :=
              Subtype.ext (by
                change deg3RotFun M d₀ (rot' e).val = _; rw [hre, deg3RotFun_opp M d₀ hdeg])
            exact h1.trans (hr2 ▸ h2)
          · have hr1 : rot' e = ⟨deg3Next M d₀ i, deg3Keep_next M d₀ hdeg i⟩ :=
              Subtype.ext (by
                change deg3RotFun M d₀ e.val = _; rw [hd, deg3RotFun_dart M d₀ hdeg]; simp [hc2])
            exact hr1 ▸ h1
        · by_cases ha : e.val = deg3Opp M d₀ i
          · have hr1 : rot' e = ⟨deg3Next M d₀ i, deg3Keep_next M d₀ hdeg i⟩ :=
              Subtype.ext (by change deg3RotFun M d₀ e.val = _; rw [ha, deg3RotFun_opp M d₀ hdeg])
            exact hr1 ▸ (⟨1, rfl⟩ : rot'.SameCycle e (rot' e))
          · have hnd : ∀ j : Fin 3, e.val ≠ deg3Dart M d₀ j := fun j h ↦ by
              have hij : j = i := deg3Nbr_injective M d₀ hdeg
                (show M.vertOf (deg3Opp M d₀ j) = M.vertOf (deg3Opp M d₀ i) by
                  rw [← deg3VertVal_dart M d₀ hdeg j, ← h, he])
              exact hd (hij ▸ h)
            have hev : M.vertOf e.val = M.vertOf (deg3Opp M d₀ i) :=
              (deg3VertVal_nd M d₀ e.val hnd).symm.trans he
            have hsc : M.rot.SameCycle (deg3Next M d₀ i) e.val :=
              M.vertOf_eq_iff.mp ((deg3Next_vertOf M d₀ i).trans hev.symm)
            obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp hsc
            let P : ℕ → Prop := fun m ↦ (M.rot ^ m) (deg3Next M d₀ i) = e.val
            have hP : ∃ m, P m := ⟨k, hk⟩
            let m₀ := Nat.find hP
            have hm₀ : (M.rot ^ m₀) (deg3Next M d₀ i) = e.val := Nat.find_spec hP
            have hstep : ∀ n ≤ m₀,
                ((rot' ^ n) ⟨deg3Next M d₀ i, deg3Keep_next M d₀ hdeg i⟩).val =
                  (M.rot ^ n) (deg3Next M d₀ i) := by
              intro n hn
              induction n with
              | zero => rfl
              | succ n ih =>
                rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]
                have hprev := ih (Nat.le_of_lt hn)
                change deg3RotFun M d₀ ((rot' ^ n) _).val = _; rw [hprev]
                have hv_cur : M.vertOf ((M.rot ^ n) (deg3Next M d₀ i)) =
                    M.vertOf (deg3Opp M d₀ i) := by
                  have : M.rot.SameCycle (deg3Next M d₀ i) ((M.rot ^ n) (deg3Next M d₀ i)) :=
                    ⟨n, by simp⟩
                  exact (M.vertOf_eq_iff.mpr this.symm).trans (deg3Next_vertOf M d₀ i)
                have hne_a : (M.rot ^ n) (deg3Next M d₀ i) ≠ deg3Opp M d₀ i := fun hEq ↦ by
                  have hcyc : (M.rot ^ (n + 1)) (deg3Next M d₀ i) = deg3Next M d₀ i := by
                    rw [pow_succ', Perm.mul_apply, hEq]; rfl
                  have hlt : m₀ - (n + 1) < m₀ := by omega
                  have hsh : (M.rot ^ (m₀ - (n + 1))) (deg3Next M d₀ i) = e.val := by
                    rw [← hcyc, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hn, hm₀]
                  exact Nat.find_min hP hlt hsh
                have hne_x : (M.rot ^ n) (deg3Next M d₀ i) ≠ deg3Prev M d₀ i := fun hEq ↦ by
                  have h1 : (M.rot ^ (n + 1)) (deg3Next M d₀ i) = deg3Opp M d₀ i := by
                    rw [pow_succ', Perm.mul_apply, hEq]; simp [deg3Prev]
                  by_cases hnm : n + 1 = m₀
                  · exact ha (by rw [← hm₀, ← hnm, h1])
                  · have h2 : (M.rot ^ (n + 2)) (deg3Next M d₀ i) = deg3Next M d₀ i := by
                      rw [pow_succ', Perm.mul_apply, h1]; rfl
                    have hle2 : n + 2 ≤ m₀ := by omega
                    have hlt : m₀ - (n + 2) < m₀ := by omega
                    have hsh : (M.rot ^ (m₀ - (n + 2))) (deg3Next M d₀ i) = e.val := by
                      rw [← h2, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle2, hm₀]
                    exact Nat.find_min hP hlt hsh
                have ho : ∀ j : Fin 3, (M.rot ^ n) (deg3Next M d₀ i) ≠ deg3Prev M d₀ j ∧
                    (M.rot ^ n) (deg3Next M d₀ i) ≠ deg3Dart M d₀ j ∧
                    (M.rot ^ n) (deg3Next M d₀ i) ≠ deg3Opp M d₀ j := fun j ↦
                  ⟨fun h ↦ by
                      have := deg3Nbr_injective M d₀ hdeg
                        (hv_cur.symm.trans (h ▸ deg3Prev_vertOf M d₀ j))
                      subst this; exact hne_x h,
                   fun h ↦ deg3Nbr_ne_center M d₀ i
                      (hv_cur.symm.trans (h ▸ deg3Dart_vertOf M d₀ j)),
                   fun h ↦ by
                      have := deg3Nbr_injective M d₀ hdeg (hv_cur.symm.trans (by rw [h]))
                      subst this; exact hne_a h⟩
                exact deg3RotFun_other M d₀ _ ho
            exact Perm.SameCycle.symm ⟨(m₀ : ℤ), Subtype.ext (by
              rw [zpow_natCast]; exact (hstep m₀ le_rfl).trans hm₀)⟩
    intro e₁ e₂ hEq
    have hVal : deg3VertVal M d₀ e₁.val = deg3VertVal M d₀ e₂.val := congrArg Subtype.val hEq
    by_cases hu' : ∃ i : Fin 3, deg3VertVal M d₀ e₁.val = M.vertOf (deg3Opp M d₀ i)
    · rcases hu' with ⟨i, hi⟩
      exact (hreach_y i e₁ hi).trans (hreach_y i e₂ (hVal.symm.trans hi)).symm
    · have hnd1 : ∀ i : Fin 3, e₁.val ≠ deg3Dart M d₀ i := fun i h ↦
        hu' ⟨i, by rw [h, deg3VertVal_dart M d₀ hdeg]⟩
      have hnd2 : ∀ i : Fin 3, e₂.val ≠ deg3Dart M d₀ i := fun i h ↦
        hu' ⟨i, by rw [hVal, h, deg3VertVal_dart M d₀ hdeg]⟩
      have hv1 : M.vertOf e₁.val = deg3VertVal M d₀ e₁.val :=
        (deg3VertVal_nd M d₀ e₁.val hnd1).symm
      have hv2 : M.vertOf e₂.val = deg3VertVal M d₀ e₁.val :=
        (deg3VertVal_nd M d₀ e₂.val hnd2).symm.trans hVal.symm
      obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp
        (M.vertOf_eq_iff.mp (hv1.trans hv2.symm))
      have hpow : ∀ n : ℕ, ((rot' ^ n) e₁).val = (M.rot ^ n) e₁.val := fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]
          change deg3RotFun M d₀ ((rot' ^ n) e₁).val = _; rw [ih]
          have hv_n : M.vertOf ((M.rot ^ n) e₁.val) = deg3VertVal M d₀ e₁.val := by
            have : M.rot.SameCycle e₁.val ((M.rot ^ n) e₁.val) := ⟨n, by simp⟩
            exact (M.vertOf_eq_iff.mpr this.symm).trans hv1
          have ho : ∀ i : Fin 3, (M.rot ^ n) e₁.val ≠ deg3Prev M d₀ i ∧
              (M.rot ^ n) e₁.val ≠ deg3Dart M d₀ i ∧
              (M.rot ^ n) e₁.val ≠ deg3Opp M d₀ i := fun i ↦
            ⟨fun h ↦ hu' ⟨i, hv_n.symm.trans (h ▸ deg3Prev_vertOf M d₀ i)⟩,
             fun h ↦ deg3VertVal_ne_center M d₀ hdeg e₁.val
               (hv_n.symm.trans (h ▸ deg3Dart_vertOf M d₀ i)),
             fun h ↦ hu' ⟨i, hv_n.symm.trans (by rw [h])⟩⟩
          exact deg3RotFun_other M d₀ _ ho
      exact ⟨(k : ℤ), Subtype.ext (by rw [zpow_natCast]; exact (hpow k).trans hk)⟩
  dartVertEquivOfMap rot' πV hπV_rot hπV_surj hπV_fib

@[simp]
theorem deg3VertEquiv_mk (hdeg : M.degree (M.vertOf d₀) = 3)
    (e : {e : D // deg3Keep M d₀ e}) :
    (deg3VertEquiv M d₀ hdeg (dartVertMk (deg3Rot M d₀ hdeg) e)).val =
      deg3VertVal M d₀ e.val := rfl

theorem deg3TriDart_vert (hdeg : M.degree (M.vertOf d₀) = 3) (i : Fin 3) :
    (deg3VertEquiv M d₀ hdeg (dartVertMk (deg3Rot M d₀ hdeg) (deg3TriDart M d₀ hdeg i))).val =
      M.vertOf (deg3Opp M d₀ i) := by
  rw [deg3VertEquiv_mk]; dsimp only [deg3TriDart]
  split_ifs
  · exact deg3VertVal_dart M d₀ hdeg i
  · rw [deg3VertVal_nd M d₀ _ (fun j ↦ (deg3Dart_ne_prev M d₀ j i).symm), deg3Prev_vertOf]

theorem deg3TriDart_inv_vert (hdeg : M.degree (M.vertOf d₀) = 3) (i : Fin 3) :
    (deg3VertEquiv M d₀ hdeg
      (dartVertMk (deg3Rot M d₀ hdeg) (deg3Inv M d₀ hdeg (deg3TriDart M d₀ hdeg i)))).val =
      M.vertOf (deg3Opp M d₀ (i + 1)) := by
  rw [deg3VertEquiv_mk, deg3Inv_val]; dsimp only [deg3TriDart]
  split_ifs with h
  · rw [deg3InvFun_dart M d₀ hdeg,
      deg3VertVal_nd M d₀ _ (fun j ↦ (deg3Dart_ne_opp M d₀ j (i + 1)).symm)]
  · have hci : deg3Cut M d₀ i = true := by cases hc : deg3Cut M d₀ i <;> simp_all
    have ho : ∀ j : Fin 3, deg3Prev M d₀ i ≠ deg3Dart M d₀ j ∧
        deg3Prev M d₀ i ≠ deg3Opp M d₀ j := fun j ↦
      ⟨(deg3Dart_ne_prev M d₀ j i).symm, (deg3Opp_ne_prev M d₀ hdeg j i).symm⟩
    rw [deg3InvFun_other M d₀ _ ho, (deg3Cut_iff_inv M d₀ i).mp hci,
      deg3VertVal_nd M d₀ _ (fun j ↦ (deg3Dart_ne_next M d₀ j (i + 1)).symm), deg3Next_vertOf]

theorem deg3_no_loops (hdeg : M.degree (M.vertOf d₀) = 3) (e : {e : D // deg3Keep M d₀ e}) :
    ¬ (deg3Rot M d₀ hdeg).SameCycle e (deg3Inv M d₀ hdeg e) := fun hsc ↦ by
  have hEq : deg3VertVal M d₀ e.val = deg3VertVal M d₀ (deg3InvFun M d₀ e.val) := by
    have h1 := congrArg (fun q ↦ (deg3VertEquiv M d₀ hdeg q).val) (dartVertMk_eq_iff.mpr hsc)
    simpa using h1
  by_cases hd : ∃ i : Fin 3, e.val = deg3Dart M d₀ i
  · rcases hd with ⟨i, hi⟩
    rw [hi, deg3InvFun_dart M d₀ hdeg, deg3VertVal_dart M d₀ hdeg,
      deg3VertVal_nd M d₀ _ (fun j ↦ (deg3Dart_ne_opp M d₀ j (i + 1)).symm)] at hEq
    exact fin3_ne_add1 i (deg3Nbr_injective M d₀ hdeg hEq)
  · by_cases ha : ∃ i : Fin 3, e.val = deg3Opp M d₀ (i + 1)
    · rcases ha with ⟨i, hi⟩
      rw [hi, deg3InvFun_opp M d₀ hdeg, deg3VertVal_dart M d₀ hdeg,
        deg3VertVal_nd M d₀ _ (fun j ↦ (deg3Dart_ne_opp M d₀ j (i + 1)).symm)] at hEq
      exact fin3_ne_add1 i (deg3Nbr_injective M d₀ hdeg hEq.symm)
    · have ho : ∀ i : Fin 3, e.val ≠ deg3Dart M d₀ i ∧ e.val ≠ deg3Opp M d₀ i := fun i ↦
        ⟨fun h ↦ hd ⟨i, h⟩, fun h ↦ ha ⟨i + 2, by rwa [fin3_add2_add1]⟩⟩
      have ho_inv : ∀ i : Fin 3, M.inv e.val ≠ deg3Dart M d₀ i := fun i h ↦
        (ho i).2 (by rw [← M.inv_inv e.val, h]; rfl)
      rw [deg3InvFun_other M d₀ e.val ho, deg3VertVal_nd M d₀ e.val (fun i ↦ (ho i).1),
        deg3VertVal_nd M d₀ (M.inv e.val) ho_inv] at hEq
      exact M.vertOf_inv_ne e.val hEq.symm

theorem deg3_no_parallel (hdeg : M.degree (M.vertOf d₀) = 3)
    (e₁ e₂ : {e : D // deg3Keep M d₀ e})
    (h1 : (deg3Rot M d₀ hdeg).SameCycle e₁ e₂)
    (h2 : (deg3Rot M d₀ hdeg).SameCycle (deg3Inv M d₀ hdeg e₁) (deg3Inv M d₀ hdeg e₂)) :
    e₁ = e₂ := by
  have hv1 : deg3VertVal M d₀ e₁.val = deg3VertVal M d₀ e₂.val := by
    have := congrArg (fun q ↦ (deg3VertEquiv M d₀ hdeg q).val) (dartVertMk_eq_iff.mpr h1)
    simpa using this
  have hv2 : deg3VertVal M d₀ (deg3InvFun M d₀ e₁.val) =
      deg3VertVal M d₀ (deg3InvFun M d₀ e₂.val) := by
    have := congrArg (fun q ↦ (deg3VertEquiv M d₀ hdeg q).val) (dartVertMk_eq_iff.mpr h2)
    simpa using this
  have hcase : ∀ e : {e : D // deg3Keep M d₀ e},
      (∃ i : Fin 3, e.val = deg3Dart M d₀ i ∧ deg3Cut M d₀ i = false) ∨
      (∃ i : Fin 3, e.val = deg3Opp M d₀ (i + 1) ∧ deg3Cut M d₀ i = false) ∨
      (∀ i : Fin 3, e.val ≠ deg3Dart M d₀ i ∧ e.val ≠ deg3Opp M d₀ i) := fun e ↦ by
    by_cases hd : ∃ i : Fin 3, e.val = deg3Dart M d₀ i
    · rcases hd with ⟨i, hi⟩
      cases hci : deg3Cut M d₀ i
      · exact Or.inl ⟨i, hi, hci⟩
      · exact absurd hi (e.property i hci).1
    · by_cases ha : ∃ i : Fin 3, e.val = deg3Opp M d₀ (i + 1)
      · rcases ha with ⟨i, hi⟩
        cases hci : deg3Cut M d₀ i
        · exact Or.inr (Or.inl ⟨i, hi, hci⟩)
        · exact absurd hi (e.property i hci).2
      · exact Or.inr (Or.inr fun i ↦
          ⟨fun h ↦ hd ⟨i, h⟩, fun h ↦ ha ⟨i + 2, by rwa [fin3_add2_add1]⟩⟩)
  have hu_inj := deg3Nbr_injective M d₀ hdeg
  have hno_cross : ∀ i j : Fin 3, i = j + 1 → i + 1 = j → False := fun i j h1' h2' ↦ by
    fin_cases i <;> fin_cases j <;> simp at h1' h2'
  have hno_other : ∀ (i : Fin 3) (e : D), deg3Cut M d₀ i = false →
      (M.vertOf e = M.vertOf (deg3Opp M d₀ i) ∧
        M.vertOf (M.inv e) = M.vertOf (deg3Opp M d₀ (i + 1))) ∨
      (M.vertOf e = M.vertOf (deg3Opp M d₀ (i + 1)) ∧
        M.vertOf (M.inv e) = M.vertOf (deg3Opp M d₀ i)) → False := fun i e hci hor ↦ by
    have hadj : M.graph.Adj (M.vertOf (deg3Opp M d₀ i)) (M.vertOf (deg3Opp M d₀ (i + 1))) := by
      rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact M.graph_adj_iff.mpr ⟨fun h ↦ fin3_ne_add1 i (hu_inj h), e, ha, hb⟩
      · exact (M.graph_adj_iff.mpr ⟨fun h ↦ fin3_ne_add1 i (hu_inj h.symm), e, ha, hb⟩).symm
    have := (deg3Cut_iff_adj M d₀ hdeg i).mpr hadj; simp [hci] at this
  have hval_o : ∀ e : D, (∀ k : Fin 3, e ≠ deg3Dart M d₀ k ∧ e ≠ deg3Opp M d₀ k) →
      deg3VertVal M d₀ e = M.vertOf e ∧
      deg3VertVal M d₀ (deg3InvFun M d₀ e) = M.vertOf (M.inv e) := fun e ho ↦
    ⟨deg3VertVal_nd M d₀ e (fun k ↦ (ho k).1), by
      rw [deg3InvFun_other M d₀ e ho]
      exact deg3VertVal_nd M d₀ (M.inv e)
        fun k h ↦ (ho k).2 (by rw [← M.inv_inv e, h]; rfl)⟩
  apply Subtype.ext
  rcases hcase e₁ with ⟨i, hi, hci⟩ | ⟨i, hi, hci⟩ | ho1 <;>
    rcases hcase e₂ with ⟨j, hj, hcj⟩ | ⟨j, hj, hcj⟩ | ho2
  · rw [hi, hj, deg3VertVal_dart M d₀ hdeg, deg3VertVal_dart M d₀ hdeg] at hv1
    rw [hi, hj, hu_inj hv1]
  · rw [hi, hj, deg3VertVal_dart M d₀ hdeg,
      deg3VertVal_nd M d₀ _ (fun k ↦ (deg3Dart_ne_opp M d₀ k (j + 1)).symm)] at hv1
    rw [hi, hj, deg3InvFun_dart M d₀ hdeg, deg3InvFun_opp M d₀ hdeg,
      deg3VertVal_dart M d₀ hdeg,
      deg3VertVal_nd M d₀ _ (fun k ↦ (deg3Dart_ne_opp M d₀ k (i + 1)).symm)] at hv2
    exact False.elim (hno_cross i j (hu_inj hv1) (hu_inj hv2))
  · rw [hi, deg3VertVal_dart M d₀ hdeg, (hval_o e₂.val ho2).1] at hv1
    rw [hi, deg3InvFun_dart M d₀ hdeg,
      deg3VertVal_nd M d₀ _ (fun k ↦ (deg3Dart_ne_opp M d₀ k (i + 1)).symm),
      (hval_o e₂.val ho2).2] at hv2
    exact False.elim (hno_other i e₂.val hci (Or.inl ⟨hv1.symm, hv2.symm⟩))
  · rw [hi, hj, deg3VertVal_dart M d₀ hdeg,
      deg3VertVal_nd M d₀ _ (fun k ↦ (deg3Dart_ne_opp M d₀ k (i + 1)).symm)] at hv1
    rw [hi, hj, deg3InvFun_opp M d₀ hdeg, deg3InvFun_dart M d₀ hdeg,
      deg3VertVal_dart M d₀ hdeg,
      deg3VertVal_nd M d₀ _ (fun k ↦ (deg3Dart_ne_opp M d₀ k (j + 1)).symm)] at hv2
    exact False.elim (hno_cross j i (hu_inj hv1).symm (hu_inj hv2).symm)
  · rw [hi, hj, deg3VertVal_nd M d₀ _ (fun k ↦ (deg3Dart_ne_opp M d₀ k (i + 1)).symm),
      deg3VertVal_nd M d₀ _ (fun k ↦ (deg3Dart_ne_opp M d₀ k (j + 1)).symm)] at hv1
    rw [hi, hj, hu_inj hv1]
  · rw [hi, deg3VertVal_nd M d₀ _ (fun k ↦ (deg3Dart_ne_opp M d₀ k (i + 1)).symm),
      (hval_o e₂.val ho2).1] at hv1
    rw [hi, deg3InvFun_opp M d₀ hdeg, deg3VertVal_dart M d₀ hdeg, (hval_o e₂.val ho2).2] at hv2
    exact False.elim (hno_other i e₂.val hci (Or.inr ⟨hv1.symm, hv2.symm⟩))
  · rw [hj, deg3VertVal_dart M d₀ hdeg, (hval_o e₁.val ho1).1] at hv1
    rw [hj, deg3InvFun_dart M d₀ hdeg,
      deg3VertVal_nd M d₀ _ (fun k ↦ (deg3Dart_ne_opp M d₀ k (j + 1)).symm),
      (hval_o e₁.val ho1).2] at hv2
    exact False.elim (hno_other j e₁.val hcj (Or.inl ⟨hv1, hv2⟩))
  · rw [hj, deg3VertVal_nd M d₀ _ (fun k ↦ (deg3Dart_ne_opp M d₀ k (j + 1)).symm),
      (hval_o e₁.val ho1).1] at hv1
    rw [hj, deg3InvFun_opp M d₀ hdeg, deg3VertVal_dart M d₀ hdeg, (hval_o e₁.val ho1).2] at hv2
    exact False.elim (hno_other j e₁.val hcj (Or.inr ⟨hv1, hv2⟩))
  · rw [(hval_o e₁.val ho1).1, (hval_o e₂.val ho2).1] at hv1
    rw [(hval_o e₁.val ho1).2, (hval_o e₂.val ho2).2] at hv2
    exact M.no_parallel e₁.val e₂.val (M.vertOf_eq_iff.mp hv1) (M.vertOf_eq_iff.mp hv2)

theorem deg3_vertexConnected_three (h12 : 12 < Fintype.card D)
    (hdeg : M.degree (M.vertOf d₀) = 3) :
    (dartGraph (deg3Rot M d₀ hdeg) (deg3Inv M d₀ hdeg)).IsVertexConnected 3 := by
  classical
  let rot' := deg3Rot M d₀ hdeg
  let inv' := deg3Inv M d₀ hdeg
  let eV := deg3VertEquiv M d₀ hdeg
  let G' := dartGraph rot' inv'
  let v := M.vertOf d₀
  let u := fun i : Fin 3 ↦ M.vertOf (deg3Opp M d₀ i)
  have hinv'_invol : Function.Involutive inv' := fun e ↦
    Subtype.ext (deg3InvFun_involutive M d₀ hdeg e.val)
  have hG'_tri : ∀ i j : Fin 3, i ≠ j →
      G'.Adj (eV.symm ⟨u i, deg3Nbr_ne_center M d₀ i⟩)
        (eV.symm ⟨u j, deg3Nbr_ne_center M d₀ j⟩) := fun i j hij ↦ by
    have hadj_step : ∀ k : Fin 3,
        G'.Adj (eV.symm ⟨u k, deg3Nbr_ne_center M d₀ k⟩)
          (eV.symm ⟨u (k + 1), deg3Nbr_ne_center M d₀ (k + 1)⟩) := fun k ↦ by
      rw [dartGraph_adj_iff hinv'_invol]
      refine ⟨fun h ↦ fin3_ne_add1 k
          (deg3Nbr_injective M d₀ hdeg (congrArg Subtype.val (eV.symm.injective h))),
        deg3TriDart M d₀ hdeg k,
        eV.injective (by
          rw [Equiv.apply_symm_apply]; exact Subtype.ext (deg3TriDart_vert M d₀ hdeg k)),
        eV.injective (by
          rw [Equiv.apply_symm_apply]; exact Subtype.ext (deg3TriDart_inv_vert M d₀ hdeg k))⟩
    rcases fin3_cases3 i j with rfl | rfl | rfl
    · exact absurd rfl hij
    · exact hadj_step i
    · have := (hadj_step (i + 2)).symm; rwa [fin3_add2_add1] at this
  have hG'_sub : ∀ {p q : {z : M.Vert // z ≠ v}},
      M.graph.Adj p.val q.val → G'.Adj (eV.symm p) (eV.symm q) := by
    intro p q hadj
    obtain ⟨hne, e, hep, heq⟩ := M.graph_adj_iff.mp hadj
    have ho : ∀ i : Fin 3, e ≠ deg3Dart M d₀ i ∧ e ≠ deg3Opp M d₀ i := fun i ↦
      ⟨fun h ↦ p.property (hep.symm.trans (h ▸ deg3Dart_vertOf M d₀ i)),
       fun h ↦ q.property (heq.symm.trans (by rw [h, deg3Opp, M.inv_inv, deg3Dart_vertOf]))⟩
    have ho_inv : ∀ i : Fin 3, M.inv e ≠ deg3Dart M d₀ i := fun i h ↦
      (ho i).2 (by rw [← M.inv_inv e, h]; rfl)
    rw [dartGraph_adj_iff hinv'_invol]
    refine ⟨fun h ↦ hne (congrArg Subtype.val (eV.symm.injective h)),
      ⟨e, deg3Keep_other M d₀ e ho⟩,
      eV.injective (by
        rw [Equiv.apply_symm_apply]; apply Subtype.ext
        rw [deg3VertEquiv_mk, deg3VertVal_nd M d₀ e (fun i ↦ (ho i).1)]; exact hep),
      eV.injective (by
        rw [Equiv.apply_symm_apply]; apply Subtype.ext
        rw [deg3VertEquiv_mk, deg3Inv_val, deg3InvFun_other M d₀ e ho,
          deg3VertVal_nd M d₀ (M.inv e) ho_inv]; exact heq)⟩
  rw [isVertexConnected_iff]
  refine ⟨?_, ?_⟩
  · have h5 := five_le_natCard_vert_of_twelve_lt M h12
    let : Fintype M.Vert := @Fintype.ofFinite _ (Quotient.finite _)
    let : Fintype (dartVert rot') := @Fintype.ofFinite _ (Quotient.finite _)
    have hcardV' : Fintype.card (dartVert rot') = Fintype.card M.Vert - 1 := by
      rw [Fintype.card_congr eV, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    rw [ENat.card_eq_coe_fintype_card]; norm_cast
    change 3 + 1 ≤ Fintype.card (dartVert rot')
    rw [Nat.card_eq_fintype_card] at h5; omega
  · intro S' hS'
    let S : Set M.Vert := (fun z : {z : M.Vert // z ≠ v} ↦ z.val) '' (eV '' S')
    have hS_card : S.encard < 3 := by
      rw [Function.Injective.encard_image Subtype.val_injective,
        Function.Injective.encard_image eV.injective]
      exact hS'
    have hpre := (isVertexConnected_iff.mp M.vertexConnected_three).2 hS_card
    have hmemS : ∀ z : {z : M.Vert // z ≠ v}, z.val ∉ S → eV.symm z ∉ S' := fun z hz hIn ↦
      hz ⟨z, ⟨eV.symm z, hIn, eV.apply_symm_apply z⟩, rfl⟩
    have hshortcut : ∀ (n : ℕ) (p q : {x : M.Vert // x ∈ Sᶜ})
        (W : (M.graph.induce Sᶜ).Walk p q), W.length ≤ n →
        ∀ (hp : p.val ≠ v) (hq : q.val ≠ v),
        (G'.induce (S')ᶜ).Reachable
          ⟨eV.symm ⟨p.val, hp⟩, hmemS ⟨p.val, hp⟩ p.property⟩
          ⟨eV.symm ⟨q.val, hq⟩, hmemS ⟨q.val, hq⟩ q.property⟩ := by
      intro n
      induction n with
      | zero =>
        intro p q W hlen hp hq
        cases W with
        | nil => rfl
        | cons _ _ => simp at hlen
      | succ n ih =>
        intro p q W hlen hp hq
        cases W with
        | nil => rfl
        | @cons _ m _ hadj W' =>
          by_cases hm : m.val = v
          · cases W' with
            | nil => exact absurd hm hq
            | @cons _ m₂ _ hadj₂ W'' =>
              have hm2 : m₂.val ≠ v := fun hEq ↦ by
                have h1 : M.graph.Adj m.val m₂.val := hadj₂
                rw [hm, hEq] at h1
                exact M.graph.loopless.irrefl v h1
              have hrec := ih m₂ q W'' (by simp at hlen; omega) hm2 hq
              by_cases hpm2 : p.val = m₂.val
              · have hEq : (⟨eV.symm ⟨p.val, hp⟩, hmemS ⟨p.val, hp⟩ p.property⟩ :
                    {x // x ∈ (S')ᶜ}) =
                    ⟨eV.symm ⟨m₂.val, hm2⟩, hmemS ⟨m₂.val, hm2⟩ m₂.property⟩ :=
                  Subtype.ext (congrArg eV.symm (Subtype.ext hpm2))
                rwa [hEq]
              · have hadj1 : M.graph.Adj v p.val := by
                  have h1 : M.graph.Adj m.val p.val := hadj.symm; rwa [hm] at h1
                have hadj2 : M.graph.Adj v m₂.val := by
                  have h1 : M.graph.Adj m.val m₂.val := hadj₂; rwa [hm] at h1
                obtain ⟨_, dp, hdp1, hdp2⟩ := M.graph_adj_iff.mp hadj1
                obtain ⟨i, rfl⟩ := (vertOf_eq_deg3_iff M d₀ hdeg dp).mp hdp1
                obtain ⟨_, dm, hdm1, hdm2⟩ := M.graph_adj_iff.mp hadj2
                obtain ⟨j, rfl⟩ := (vertOf_eq_deg3_iff M d₀ hdeg dm).mp hdm1
                have hij : i ≠ j := fun h ↦ hpm2 (hdp2.symm.trans (h ▸ hdm2))
                have hadj' : (G'.induce (S')ᶜ).Adj
                    ⟨eV.symm ⟨p.val, hp⟩, hmemS ⟨p.val, hp⟩ p.property⟩
                    ⟨eV.symm ⟨m₂.val, hm2⟩, hmemS ⟨m₂.val, hm2⟩ m₂.property⟩ := by
                  have hp_eq : (⟨p.val, hp⟩ : {z : M.Vert // z ≠ v}) =
                      ⟨u i, deg3Nbr_ne_center M d₀ i⟩ := Subtype.ext hdp2.symm
                  have hm2_eq : (⟨m₂.val, hm2⟩ : {z : M.Vert // z ≠ v}) =
                      ⟨u j, deg3Nbr_ne_center M d₀ j⟩ := Subtype.ext hdm2.symm
                  change G'.Adj (eV.symm ⟨p.val, hp⟩) (eV.symm ⟨m₂.val, hm2⟩)
                  rw [hp_eq, hm2_eq]; exact hG'_tri i j hij
                exact (SimpleGraph.Adj.reachable hadj').trans hrec
          · have hrec := ih m q W' (by simp at hlen; omega) hm hq
            have hadj' : (G'.induce (S')ᶜ).Adj
                ⟨eV.symm ⟨p.val, hp⟩, hmemS ⟨p.val, hp⟩ p.property⟩
                ⟨eV.symm ⟨m.val, hm⟩, hmemS ⟨m.val, hm⟩ m.property⟩ := hG'_sub hadj
            exact (SimpleGraph.Adj.reachable hadj').trans hrec
    intro p' q'
    have hpS : (eV p'.val).val ∈ Sᶜ := fun hIn ↦ by
      rcases hIn with ⟨z, ⟨r, hrS', hrz⟩, hEq⟩
      exact p'.property (eV.injective (hrz.trans (Subtype.ext hEq)) ▸ hrS')
    have hqS : (eV q'.val).val ∈ Sᶜ := fun hIn ↦ by
      rcases hIn with ⟨z, ⟨r, hrS', hrz⟩, hEq⟩
      exact q'.property (eV.injective (hrz.trans (Subtype.ext hEq)) ▸ hrS')
    obtain ⟨W⟩ := hpre ⟨(eV p'.val).val, hpS⟩ ⟨(eV q'.val).val, hqS⟩
    have hr := hshortcut W.length ⟨(eV p'.val).val, hpS⟩ ⟨(eV q'.val).val, hqS⟩ W le_rfl
      (eV p'.val).property (eV q'.val).property
    have hp_eq : (⟨eV.symm ⟨(eV p'.val).val, (eV p'.val).property⟩,
        hmemS ⟨(eV p'.val).val, (eV p'.val).property⟩ hpS⟩ : {x // x ∈ (S')ᶜ}) = p' :=
      Subtype.ext (eV.symm_apply_apply p'.val)
    have hq_eq : (⟨eV.symm ⟨(eV q'.val).val, (eV q'.val).property⟩,
        hmemS ⟨(eV q'.val).val, (eV q'.val).property⟩ hqS⟩ : {x // x ∈ (S')ᶜ}) = q' :=
      Subtype.ext (eV.symm_apply_apply q'.val)
    rwa [hp_eq, hq_eq] at hr

end StarDec

end PolyhedralDeg3

end SimpleGraph
