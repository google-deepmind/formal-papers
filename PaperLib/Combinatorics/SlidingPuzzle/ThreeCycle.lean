module

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Three-Cycle Closure, Pivot Generation, and Alternating Stabilizers

This module develops general permutation-group algebra for `3`-cycles `Equiv.swap a b * Equiv.swap
b c`, the `Equiv.Perm.ThreeCyclesIn` closure predicate (with triple, pivot, and one- and two-vertex
extension criteria), pivot generation of alternating subgroups, support-localized alternating
characterization, existence of odd point-fixing permutations, and the canonical isomorphism between
the point-stabilizer alternating subgroup and `alternatingGroup {x : α // x ≠ u₀}`.

## Main declarations

- `Equiv.Perm.threeCycle_rot_left`, `Equiv.Perm.threeCycle_rot_right`,
  `Equiv.Perm.threeCycle_inv_eq`, `Equiv.Perm.threeCycle_cube_eq_one`,
  `Equiv.Perm.threeCycle_ne_one`, `Equiv.Perm.orderOf_threeCycle`,
  `Equiv.Perm.conj_threeCycle`, `Equiv.Perm.ofSubtype_threeCycle`: cyclic rotation, inversion,
  order-three, conjugation, and subtype-extension identities for `3`-cycles.
- `Equiv.Perm.threeCycle_four_point_eq`, `Equiv.Perm.threeCycle_pivot_snd_eq`,
  `Equiv.Perm.threeCycle_pivot_fst_eq`, `Equiv.Perm.threeCycle_prod_mem_of_pivot`: four-point and
  pivot reduction formulas generating all `3`-cycles supported in a predicate `P`.
- `Equiv.Perm.ThreeCyclesIn`, `Equiv.Perm.ThreeCyclesIn.mono`,
  `Equiv.Perm.ThreeCyclesIn.mono_subgroup`, `Equiv.Perm.ThreeCyclesIn.of_triple`,
  `Equiv.Perm.threeCyclesIn_of_pivot`, `Equiv.Perm.ThreeCyclesIn.insert_of_mem_threeCycle`,
  `Equiv.Perm.ThreeCyclesIn.insert_two_of_mem_threeCycle`: `3`-cycle closure predicate and
  inductive extension lemmas.
- `Equiv.Perm.ThreeCyclesIn.mem_of_alternatingGroup_support_subset`,
  `Equiv.Perm.ThreeCyclesIn.mem_of_alternatingGroup_fix`,
  `Equiv.Perm.forall_alt_support_subset_mem_iff_threeCycles`,
  `Equiv.Perm.alternatingGroup_subset_of_pivot`,
  `Equiv.Perm.closure_pivotThreeCycles_eq_alternatingGroup`: alternating-group generation from
  `3`-cycles and pivot families.
- `Equiv.Perm.exists_sign_eq_neg_one_fix_iff_three_le_card`: existence of an odd permutation
  fixing a point `v₀` iff `3 ≤ Fintype.card α`.
- `Equiv.Perm.alternatingInfStabilizerMulEquiv`: canonical multiplicative isomorphism
  `↥(alternatingGroup α ⊓ MulAction.stabilizer (Equiv.Perm α) u₀) ≃*`
  `alternatingGroup {x // x ≠ u₀}`.

## References

* Viren Khandal, *Modeling the 15 Tile Puzzle Through the Lens of Group Theory*,
  arXiv:2112.11634 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Equiv.Perm

/-! ### Three-cycle algebra, conjugation, and subtype identities -/

section BasicIdentities

variable {α : Type*} [DecidableEq α]

/-- Left cyclic rotation of a three-cycle `(a b)(b c) = (b c)(c a)` for pairwise distinct
`a, b, c : α`. -/
theorem threeCycle_rot_left {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Equiv.swap a b * Equiv.swap b c = Equiv.swap b c * Equiv.swap c a := by
  ext x
  simp only [mul_apply, Equiv.swap_apply_def]
  grind

/-- Right cyclic rotation of a three-cycle `(a b)(b c) = (c a)(a b)` for pairwise distinct
`a, b, c : α`. -/
theorem threeCycle_rot_right {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Equiv.swap a b * Equiv.swap b c = Equiv.swap c a * Equiv.swap a b := by
  rw [threeCycle_rot_left hab hbc hac, threeCycle_rot_left hbc hac.symm hab.symm]

/-- Inversion of a three-cycle `((a b)(b c))⁻¹ = (a c)(c b)` for pairwise distinct `a, b, c : α`. -/
theorem threeCycle_inv_eq {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (Equiv.swap a b * Equiv.swap b c)⁻¹ = Equiv.swap a c * Equiv.swap c b := by
  rw [mul_inv_rev, swap_inv, swap_inv, Equiv.swap_comm b c, Equiv.swap_comm a b,
    ← threeCycle_rot_left hac hbc.symm hab]

/-- Every three-cycle `Equiv.swap a b * Equiv.swap b c` for pairwise distinct `a, b, c : α`
satisfies `(Equiv.swap a b * Equiv.swap b c) ^ 3 = 1`. -/
theorem threeCycle_cube_eq_one {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (Equiv.swap a b * Equiv.swap b c) ^ 3 = 1 := by
  have h1 := threeCycle_rot_left hab hbc hac
  have h2 := threeCycle_rot_right hab hbc hac
  calc
    (Equiv.swap a b * Equiv.swap b c) ^ 3
      = (Equiv.swap a b * Equiv.swap b c) *
          (Equiv.swap a b * Equiv.swap b c) *
          (Equiv.swap a b * Equiv.swap b c) := by rw [pow_succ, pow_two, mul_assoc]
    _ = (Equiv.swap a b * Equiv.swap b c) *
          (Equiv.swap b c * Equiv.swap c a) *
          (Equiv.swap c a * Equiv.swap a b) := by rw [← h1, ← h2]
    _ = 1 := by simp [mul_assoc]

/-- Every three-cycle `Equiv.swap a b * Equiv.swap b c` for pairwise distinct `a, b, c : α` is
distinct from `1`. -/
theorem threeCycle_ne_one {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Equiv.swap a b * Equiv.swap b c ≠ 1 := by
  intro h
  have hb := congrArg (fun σ : Perm α ↦ σ b) ((threeCycle_rot_left hab hbc hac).symm.trans h)
  rw [mul_apply, Equiv.swap_apply_of_ne_of_ne hbc hab.symm, Equiv.swap_apply_left,
    one_apply] at hb
  exact hbc.symm hb

/-- Every three-cycle `Equiv.swap a b * Equiv.swap b c` for pairwise distinct `a, b, c : α` has
multiplicative order `3`. -/
theorem orderOf_threeCycle {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    orderOf (Equiv.swap a b * Equiv.swap b c) = 3 := by
  have hdvd : orderOf (Equiv.swap a b * Equiv.swap b c) ∣ 3 :=
    orderOf_dvd_of_pow_eq_one (threeCycle_cube_eq_one hab hbc hac)
  have hne1 : orderOf (Equiv.swap a b * Equiv.swap b c) ≠ 1 :=
    mt orderOf_eq_one_iff.mp (threeCycle_ne_one hab hbc hac)
  exact ((Nat.dvd_prime Nat.prime_three).mp hdvd).resolve_left hne1

/-- Conjugating a three-cycle `Equiv.swap a b * Equiv.swap b c` by `σ` yields
`Equiv.swap (σ a) (σ b) * Equiv.swap (σ b) (σ c)`. -/
theorem conj_threeCycle (σ : Perm α) (a b c : α) :
    σ * (Equiv.swap a b * Equiv.swap b c) * σ⁻¹ =
      Equiv.swap (σ a) (σ b) * Equiv.swap (σ b) (σ c) := by
  calc
    σ * (Equiv.swap a b * Equiv.swap b c) * σ⁻¹
      = (σ * Equiv.swap a b * σ⁻¹) * (σ * Equiv.swap b c * σ⁻¹) := by simp [mul_assoc]
    _ = Equiv.swap (σ a) (σ b) * Equiv.swap (σ b) (σ c) := by
      rw [← Equiv.swap_apply_apply, ← Equiv.swap_apply_apply]

/-- Extending a product of two adjacent subtype swaps via `Equiv.Perm.ofSubtype` yields the
corresponding product of swaps in `α`. -/
theorem ofSubtype_threeCycle (P : α → Prop) [DecidablePred P] (x y z : {w : α // P w}) :
    ofSubtype (Equiv.swap x y * Equiv.swap y z) =
      Equiv.swap x.val y.val * Equiv.swap y.val z.val := by
  rw [map_mul, Equiv.Perm.ofSubtype_swap_eq, Equiv.Perm.ofSubtype_swap_eq]

/-- Four-point decomposition `(a b)(b c) = (a d)(d c) * (b d)(d a)` for pairwise distinct
`a, b, c, d : α`. -/
theorem threeCycle_four_point_eq {a b c d : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) :
    Equiv.swap a b * Equiv.swap b c =
      (Equiv.swap a d * Equiv.swap d c) * (Equiv.swap b d * Equiv.swap d a) := by
  rw [threeCycle_rot_right had hcd.symm hac, threeCycle_rot_left hbd had.symm hab.symm,
    mul_assoc, ← mul_assoc (Equiv.swap a d), Equiv.swap_comm d a, swap_mul_self, one_mul,
    ← threeCycle_rot_right hab hbc hac]

/-- Cancellation identity at the second pivot `q`:
`(x q)(q y) = ((p q)(q x))⁻¹ * ((p q)(q y))`. -/
theorem threeCycle_pivot_snd_eq (p q x y : α) :
    Equiv.swap x q * Equiv.swap q y =
      (Equiv.swap p q * Equiv.swap q x)⁻¹ * (Equiv.swap p q * Equiv.swap q y) := by
  rw [mul_inv_rev, swap_inv, swap_inv, mul_assoc, ← mul_assoc (Equiv.swap p q),
    swap_mul_self, one_mul, Equiv.swap_comm q x]

/-- Cancellation identity at the first pivot `p`: for `p ≠ q` and `x, y ∉ {p, q}`,
`(x p)(p y) = ((p q)(q x)) * ((p q)(q y))⁻¹`. -/
theorem threeCycle_pivot_fst_eq {p q x y : α}
    (hpq : p ≠ q) (hxp : x ≠ p) (hxq : x ≠ q) (hyp : y ≠ p) (hyq : y ≠ q) :
    Equiv.swap x p * Equiv.swap p y =
      (Equiv.swap p q * Equiv.swap q x) * (Equiv.swap p q * Equiv.swap q y)⁻¹ := by
  rw [threeCycle_rot_right hpq hxq.symm hxp.symm, threeCycle_inv_eq hpq hyq.symm hyp.symm,
    threeCycle_rot_right hyp.symm hyq hpq, Equiv.swap_comm q p, mul_assoc,
    ← mul_assoc (Equiv.swap p q), swap_mul_self, one_mul]

private lemma threeCycle_pivot_snd_mem {H : Subgroup (Perm α)} {p q : α} (hpq : p ≠ q)
    (P : α → Prop)
    (hgen : ∀ x : α, x ≠ p → x ≠ q → P x → Equiv.swap p q * Equiv.swap q x ∈ H)
    {x y : α} (hxy : x ≠ y) (hxq : x ≠ q) (hyq : y ≠ q) (hx : P x) (hy : P y) :
    Equiv.swap x q * Equiv.swap q y ∈ H := by
  by_cases hxp : x = p
  · subst hxp
    exact hgen y hxy.symm hyq hy
  · by_cases hyp : y = p
    · subst hyp
      rw [← threeCycle_rot_left (Ne.symm hxp) hxq hpq,
        ← threeCycle_inv_eq hpq hxq.symm (Ne.symm hxp)]
      exact H.inv_mem (hgen x hxp hxq hx)
    · rw [threeCycle_pivot_snd_eq p q x y]
      exact H.mul_mem (H.inv_mem (hgen x hxp hxq hx)) (hgen y hyp hyq hy)

/-- If `H ≤ Equiv.Perm α` contains all pivot three-cycles `Equiv.swap p q * Equiv.swap q x` for
`x ≠ p`, `x ≠ q` with `P x` (where `p ≠ q`), then `H` contains `Equiv.swap a b * Equiv.swap b c`
for any pairwise distinct `a, b, c : α` satisfying `P`. -/
theorem threeCycle_prod_mem_of_pivot {H : Subgroup (Perm α)} {p q : α} (hpq : p ≠ q)
    (P : α → Prop)
    (hgen : ∀ x : α, x ≠ p → x ≠ q → P x → Equiv.swap p q * Equiv.swap q x ∈ H)
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : P a) (hb : P b) (hc : P c) :
    Equiv.swap a b * Equiv.swap b c ∈ H := by
  by_cases hbq : b = q
  · subst hbq
    exact threeCycle_pivot_snd_mem hpq P hgen hac hab hbc.symm ha hc
  · by_cases haq : a = q
    · subst haq
      rw [threeCycle_rot_right hab hbc hac]
      exact threeCycle_pivot_snd_mem hpq P hgen hbc.symm hac.symm hab.symm hc hb
    · by_cases hcq : c = q
      · subst hcq
        rw [threeCycle_rot_left hab hbc hac]
        exact threeCycle_pivot_snd_mem hpq P hgen hab.symm hbc hac hb ha
      · rw [threeCycle_four_point_eq hab hbc hac haq hbq hcq]
        exact H.mul_mem
          (threeCycle_pivot_snd_mem hpq P hgen hac haq hcq ha hc)
          (threeCycle_pivot_snd_mem hpq P hgen hab.symm hbq haq hb ha)

end BasicIdentities

/-! ### `ThreeCyclesIn` closure predicate and inductive extensions -/

section ThreeCyclesIn

variable {α : Type*} [DecidableEq α]

/-- A subset `S : Set α` is `3`-cycle closed in a subgroup `H : Subgroup (Equiv.Perm α)` if
`Equiv.swap a b * Equiv.swap b c ∈ H` for all pairwise distinct `a, b, c ∈ S`. -/
def ThreeCyclesIn (H : Subgroup (Perm α)) (S : Set α) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c → Equiv.swap a b * Equiv.swap b c ∈ H

/-- Definitional expansion of `Equiv.Perm.ThreeCyclesIn`. -/
lemma threeCyclesIn_def (H : Subgroup (Perm α)) (S : Set α) :
    ThreeCyclesIn H S =
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c →
        Equiv.swap a b * Equiv.swap b c ∈ H :=
  rfl

/-- Logical characterization of `Equiv.Perm.ThreeCyclesIn`. -/
@[simp, grind =]
theorem threeCyclesIn_iff {H : Subgroup (Perm α)} {S : Set α} :
    ThreeCyclesIn H S ↔
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c →
        Equiv.swap a b * Equiv.swap b c ∈ H :=
  Iff.rfl

/-- `ThreeCyclesIn` is downward closed under subset inclusion. -/
theorem ThreeCyclesIn.mono {H : Subgroup (Perm α)} {S T : Set α}
    (h : ThreeCyclesIn H T) (hST : S ⊆ T) : ThreeCyclesIn H S :=
  fun a ha b hb c hc hab hbc hac ↦ h a (hST ha) b (hST hb) c (hST hc) hab hbc hac

/-- `ThreeCyclesIn` is monotone in the ambient subgroup. -/
theorem ThreeCyclesIn.mono_subgroup {H₁ H₂ : Subgroup (Perm α)} {S : Set α}
    (h : ThreeCyclesIn H₁ S) (hH : H₁ ≤ H₂) : ThreeCyclesIn H₂ S :=
  fun a ha b hb c hc hab hbc hac ↦ hH (h a ha b hb c hc hab hbc hac)

/-- A single `3`-cycle on three pairwise distinct elements `a, b, c` implies `3`-cycle closure of
`{a, b, c}` in `H`. -/
theorem ThreeCyclesIn.of_triple {H : Subgroup (Perm α)} {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hmem : Equiv.swap a b * Equiv.swap b c ∈ H) :
    ThreeCyclesIn H {a, b, c} := by
  have h1 : Equiv.swap b c * Equiv.swap c a ∈ H := by
    rwa [← threeCycle_rot_left hab hbc hac]
  have h2 : Equiv.swap c a * Equiv.swap a b ∈ H := by
    rwa [← threeCycle_rot_left hbc hac.symm hab.symm]
  have hinv : Equiv.swap a c * Equiv.swap c b ∈ H := by
    rw [← threeCycle_inv_eq hab hbc hac]
    exact H.inv_mem hmem
  have h3 : Equiv.swap c b * Equiv.swap b a ∈ H := by
    rwa [← threeCycle_rot_left hac hbc.symm hab]
  have h4 : Equiv.swap b a * Equiv.swap a c ∈ H := by
    rwa [← threeCycle_rot_left hbc.symm hab.symm hac.symm]
  intro x hx y hy z hz hxy hyz hxz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> first | contradiction | assumption

/-- Pivot criterion for `3`-cycle closure: if `p ≠ q` and `Equiv.swap p q * Equiv.swap q x ∈ H` for
every `x ∈ S` distinct from `p` and `q`, then `S` is `3`-cycle closed in `H`. -/
theorem threeCyclesIn_of_pivot {H : Subgroup (Perm α)} {S : Set α} {p q : α} (hpq : p ≠ q)
    (hpivot : ∀ x ∈ S, x ≠ p → x ≠ q → Equiv.swap p q * Equiv.swap q x ∈ H) :
    ThreeCyclesIn H S :=
  fun _ ha _ hb _ hc hab hbc hac ↦
    threeCycle_prod_mem_of_pivot hpq (· ∈ S) (fun x hxp hxq hx ↦ hpivot x hx hxp hxq)
      hab hbc hac ha hb hc

/-- One-vertex extension for `3`-cycle closure: adjoining `x` to a `3`-cycle closed set `S`
preserves `3`-cycle closure whenever `Equiv.swap u v * Equiv.swap v x ∈ H` for some distinct
`u, v ∈ S`. -/
theorem ThreeCyclesIn.insert_of_mem_threeCycle {H : Subgroup (Perm α)} {S : Set α}
    (hS : ThreeCyclesIn H S) {u v x : α} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (hmem : Equiv.swap u v * Equiv.swap v x ∈ H) :
    ThreeCyclesIn H (insert x S) := by
  refine threeCyclesIn_of_pivot huv fun z hz hzu hzv ↦ ?_
  rcases Set.mem_insert_iff.mp hz with rfl | hzS
  · exact hmem
  · exact hS u hu v hv z hzS huv hzv.symm hzu.symm

/-- Two-vertex extension for `3`-cycle closure: adjoining `x` and `y` to a `3`-cycle closed set `S`
preserves `3`-cycle closure whenever `u, v ∈ S` are distinct and both
`Equiv.swap x y * Equiv.swap y v ∈ H` and `Equiv.swap u x * Equiv.swap x y ∈ H`. -/
theorem ThreeCyclesIn.insert_two_of_mem_threeCycle {H : Subgroup (Perm α)} {S : Set α}
    (hS : ThreeCyclesIn H S) {u v x y : α} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (h1 : Equiv.swap x y * Equiv.swap y v ∈ H) (h2 : Equiv.swap u x * Equiv.swap x y ∈ H) :
    ThreeCyclesIn H (insert x (insert y S)) := by
  have hinv_cycle : ∀ {w : α}, w ≠ u → w ≠ v →
      Equiv.swap u w * Equiv.swap w v ∈ H → Equiv.swap u v * Equiv.swap v w ∈ H := by
    intro w hwu hwv hmem
    rw [← threeCycle_inv_eq hwu.symm hwv huv]
    exact H.inv_mem hmem
  by_cases hxy : x = y
  · rcases hxy with rfl
    rw [Set.insert_eq_of_mem (Set.mem_insert x S)]
    by_cases hxu : u = x
    · rcases hxu with rfl; rwa [Set.insert_eq_of_mem hu]
    · by_cases hxv : v = x
      · rcases hxv with rfl; rwa [Set.insert_eq_of_mem hv]
      · rw [Equiv.swap_self, ← Equiv.Perm.one_def, one_mul] at h1
        rw [Equiv.swap_self, ← Equiv.Perm.one_def, mul_one] at h2
        exact hS.insert_of_mem_threeCycle hu hv huv
          (hinv_cycle (Ne.symm hxu) (Ne.symm hxv) (H.mul_mem h2 h1))
  · by_cases hxu : u = x
    · rcases hxu with rfl
      rw [Set.insert_eq_of_mem (Set.mem_insert_of_mem y hu)]
      by_cases hyv : v = y
      · rcases hyv with rfl; rwa [Set.insert_eq_of_mem hv]
      · exact hS.insert_of_mem_threeCycle hu hv huv
          (hinv_cycle (Ne.symm hxy) (Ne.symm hyv) h1)
    · by_cases hxv : v = x
      · rcases hxv with rfl
        rw [Set.insert_eq_of_mem (Set.mem_insert_of_mem y hv)]
        exact hS.insert_of_mem_threeCycle hu hv huv h2
      · by_cases hyu : u = y
        · rcases hyu with rfl
          rw [Set.insert_eq_of_mem hu]
          exact hS.insert_of_mem_threeCycle hu hv huv
            (by rwa [← threeCycle_rot_left (Ne.symm hxu) huv (Ne.symm hxv)])
        · by_cases hyv : v = y
          · rcases hyv with rfl
            rw [Set.insert_eq_of_mem hv]
            exact hS.insert_of_mem_threeCycle hu hv huv
              (hinv_cycle (Ne.symm hxu) (Ne.symm hxv) h2)
          · have hQ : ThreeCyclesIn H {x, y, u, v} := by
              refine threeCyclesIn_of_pivot hxy fun z hz hzx hzy ↦ ?_
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
              rcases hz with rfl | rfl | rfl | rfl
              · exact absurd rfl hzx
              · exact absurd rfl hzy
              · rwa [← threeCycle_rot_left hxu hxy hyu]
              · exact h1
            have hux : Equiv.swap u v * Equiv.swap v x ∈ H :=
              hQ u (by simp) v (by simp) x (by simp) huv hxv hxu
            have huy : Equiv.swap u v * Equiv.swap v y ∈ H :=
              hQ u (by simp) v (by simp) y (by simp) huv hyv hyu
            exact (hS.insert_of_mem_threeCycle hu hv huv huy).insert_of_mem_threeCycle
              (Set.mem_insert_of_mem y hu) (Set.mem_insert_of_mem y hv) huv hux

end ThreeCyclesIn

/-! ### Alternating-group generation and alternating stabilizer isomorphism -/

section AlternatingGeneration

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Support-localized alternating generation: if `S : Set α` is `3`-cycle closed in `H`, then every
even permutation `σ ∈ alternatingGroup α` fixing all points outside `S` belongs to `H`. -/
theorem ThreeCyclesIn.mem_of_alternatingGroup_support_subset {H : Subgroup (Perm α)} {S : Set α}
    (hH : ThreeCyclesIn H S) {σ : Perm α} (hσ : σ ∈ alternatingGroup α)
    (hsupp : ∀ x : α, x ∉ S → σ x = x) :
    σ ∈ H := by
  classical
  have hsub : ∀ x : α, σ x ∈ S ↔ x ∈ S := by
    intro x
    constructor
    · intro hσx
      by_contra hx
      exact hx ((hsupp x hx) ▸ hσx)
    · intro hx
      by_contra hσx
      have hfix : σ (σ x) = σ x := hsupp (σ x) hσx
      exact hσx ((σ.injective hfix).symm ▸ hx)
  let τ : Perm {x : α // x ∈ S} := σ.subtypePerm hsub
  have hof : ofSubtype τ = σ :=
    ofSubtype_subtypePerm hsub fun x hx ↦ by
      by_contra hxS
      exact hx (hsupp x hxS)
  have hτ_alt : τ ∈ alternatingGroup {x : α // x ∈ S} := by
    rw [mem_alternatingGroup, ← sign_ofSubtype, hof]
    exact mem_alternatingGroup.mp hσ
  have hle : alternatingGroup {x : α // x ∈ S} ≤ H.comap ofSubtype := by
    rw [← closure_three_cycles_eq_alternating, Subgroup.closure_le]
    rintro g hg
    obtain ⟨a, ha⟩ := hg.isCycle.nonempty_supportFinset
    have hnodup := hg.nodup_iff_mem_supportFinset.mpr ha
    have hfac := hg.eq_swap_mul_swap_iff_mem_supportFinset.mpr ha
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
    change ofSubtype g ∈ H
    rw [hfac, map_mul, ofSubtype_swap_eq, ofSubtype_swap_eq]
    exact hH a.val a.property (g a).val (g a).property (g (g a)).val (g (g a)).property
      (Subtype.val_injective.ne hnodup.1.1)
      (Subtype.val_injective.ne hnodup.2.1)
      (Subtype.val_injective.ne hnodup.1.2)
  rw [← hof]
  exact hle hτ_alt

/-- Alternating stabilizer generation: if `{x | x ≠ v₀}` is `3`-cycle closed in `H`, then every even
permutation `σ ∈ alternatingGroup α` fixing `v₀` lies in `H`. -/
theorem ThreeCyclesIn.mem_of_alternatingGroup_fix {H : Subgroup (Perm α)} {v₀ : α}
    (hH : ThreeCyclesIn H {x | x ≠ v₀}) {σ : Perm α} (hσ : σ ∈ alternatingGroup α)
    (hfix : σ v₀ = v₀) :
    σ ∈ H :=
  hH.mem_of_alternatingGroup_support_subset hσ fun x hx ↦ by
    have hxv₀ : x = v₀ := by simpa using hx
    exact hxv₀ ▸ hfix

/-- Exact equivalence between containing all even permutations supported in `S` and `ThreeCyclesIn H
S`. -/
theorem forall_alt_support_subset_mem_iff_threeCycles {H : Subgroup (Perm α)} {S : Set α} :
    (∀ σ : Perm α, σ ∈ alternatingGroup α → (∀ x ∉ S, σ x = x) → σ ∈ H) ↔
      ThreeCyclesIn H S := by
  refine ⟨fun hall a ha b hb c hc hab hbc hac ↦ hall _ ?_ ?_,
    fun h3 σ hσ hsupp ↦ h3.mem_of_alternatingGroup_support_subset hσ hsupp⟩
  · rw [mem_alternatingGroup, map_mul, sign_swap hab, sign_swap hbc]
    decide
  · intro x hx
    have hxa : x ≠ a := fun h ↦ hx (h ▸ ha)
    have hxb : x ≠ b := fun h ↦ hx (h ▸ hb)
    have hxc : x ≠ c := fun h ↦ hx (h ▸ hc)
    simp [Equiv.swap_apply_of_ne_of_ne hxb hxc, Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-- Every `σ ∈ alternatingGroup α` fixing all points failing `P : α → Prop` lies in any subgroup
`H ≤ Equiv.Perm α` containing all pivot three-cycles `Equiv.swap p q * Equiv.swap q x` for `x ≠ p`,
`x ≠ q` with `P x` (where `p ≠ q`). -/
theorem alternatingGroup_subset_of_pivot {H : Subgroup (Perm α)} {p q : α} (hpq : p ≠ q)
    (P : α → Prop)
    (hgen : ∀ x : α, x ≠ p → x ≠ q → P x → Equiv.swap p q * Equiv.swap q x ∈ H)
    {σ : Perm α} (hσ : σ ∈ alternatingGroup α) (hfix : ∀ x : α, ¬ P x → σ x = x) :
    σ ∈ H :=
  (threeCyclesIn_of_pivot hpq fun x hx hxp hxq ↦
    hgen x hxp hxq hx).mem_of_alternatingGroup_support_subset hσ hfix

/-- The subgroup generated by all pivot three-cycles `Equiv.swap p q * Equiv.swap q x` (`x ≠ p`,
`x ≠ q`) equals `alternatingGroup α` for any distinct `p, q : α`. -/
theorem closure_pivotThreeCycles_eq_alternatingGroup {p q : α} (hpq : p ≠ q) :
    Subgroup.closure {σ : Perm α | ∃ x : α, x ≠ p ∧ x ≠ q ∧ σ = Equiv.swap p q * Equiv.swap q x} =
      alternatingGroup α := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]
    rintro _ ⟨x, _, hxq, rfl⟩
    rw [SetLike.mem_coe, mem_alternatingGroup, map_mul, sign_swap hpq, sign_swap hxq.symm]
    decide
  · intro σ hσ
    exact alternatingGroup_subset_of_pivot hpq (fun _ ↦ True)
      (fun x hxp hxq _ ↦ Subgroup.subset_closure
        (show Equiv.swap p q * Equiv.swap q x ∈
            {τ : Perm α | ∃ y : α, y ≠ p ∧ y ≠ q ∧ τ = Equiv.swap p q * Equiv.swap q y} from
          ⟨x, hxp, hxq, rfl⟩))
      hσ (fun _ h ↦ (h trivial).elim)

/-- An odd permutation of a finite type `α` fixing a chosen element `v₀` exists if and only if
`3 ≤ Fintype.card α`. -/
theorem exists_sign_eq_neg_one_fix_iff_three_le_card (v₀ : α) :
    (∃ τ : Perm α, sign τ = -1 ∧ τ v₀ = v₀) ↔ 3 ≤ Fintype.card α := by
  constructor
  · rintro ⟨τ, hsign, hfix⟩
    have hne1 : τ ≠ 1 := fun h1 ↦ by
      rw [h1, map_one] at hsign
      exact absurd hsign (by decide)
    obtain ⟨x, hx⟩ : ∃ x : α, τ x ≠ x := by
      by_contra hall
      push Not at hall
      exact hne1 (Equiv.ext hall)
    have hxv₀ : x ≠ v₀ := fun h ↦ hx (h ▸ hfix)
    have hτxv₀ : τ x ≠ v₀ := fun h ↦ hxv₀ (τ.injective (h.trans hfix.symm))
    have hcard : ({v₀, x, τ x} : Finset α).card = 3 := by
      simp [hxv₀.symm, hτxv₀.symm, hx.symm]
    exact hcard ▸ Finset.card_le_univ _
  · intro hcard
    have hsub : 2 ≤ Fintype.card {x : α // x ≠ v₀} := by
      have hcompl : Fintype.card {x : α // x ≠ v₀} =
          Fintype.card α - Fintype.card {x : α // x = v₀} :=
        Fintype.card_subtype_compl (fun x : α ↦ x = v₀)
      have hsing : Fintype.card {x : α // x = v₀} = 1 := Fintype.card_unique
      omega
    have hnt : Nontrivial {x : α // x ≠ v₀} := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, b, hab⟩ := exists_pair_ne {x : α // x ≠ v₀}
    exact ⟨Equiv.swap a.val b.val, sign_swap (Subtype.val_injective.ne hab),
      Equiv.swap_apply_of_ne_of_ne a.property.symm b.property.symm⟩

/-- Canonical group isomorphism restricting even permutations fixing `u₀ : α` to the alternating
group on the complement subtype `{x : α // x ≠ u₀}`. -/
def alternatingInfStabilizerMulEquiv (u₀ : α) :
    ↥(alternatingGroup α ⊓ MulAction.stabilizer (Perm α) u₀) ≃*
      ↥(alternatingGroup {x : α // x ≠ u₀}) where
  toFun σ :=
    ⟨σ.val.subtypePerm (p := fun x ↦ x ≠ u₀) fun x ↦
        have hfix : σ.val u₀ = u₀ := MulAction.mem_stabilizer_iff.mp σ.property.2
        not_congr ⟨fun h ↦ σ.val.injective (h.trans hfix.symm), fun h ↦ h ▸ hfix⟩,
      by
        have hsub : ofSubtype (σ.val.subtypePerm (p := fun x ↦ x ≠ u₀) fun x ↦
            have hfix : σ.val u₀ = u₀ := MulAction.mem_stabilizer_iff.mp σ.property.2
            not_congr ⟨fun h ↦ σ.val.injective (h.trans hfix.symm), fun h ↦ h ▸ hfix⟩) = σ.val := by
          ext x
          by_cases hx : x ≠ u₀
          · lift x to {y : α // y ≠ u₀} using hx
            exact ofSubtype_apply_coe _ x
          · push Not at hx
            have hfix : σ.val u₀ = u₀ := MulAction.mem_stabilizer_iff.mp σ.property.2
            rw [hx, ofSubtype_apply_of_not_mem _ (by simp), hfix]
        rw [mem_alternatingGroup, ← sign_ofSubtype, hsub]
        exact mem_alternatingGroup.mp σ.property.1⟩
  invFun τ :=
    ⟨ofSubtype τ.val, Subgroup.mem_inf.mpr
      ⟨mem_alternatingGroup.mpr
        ((sign_ofSubtype τ.val).trans (mem_alternatingGroup.mp τ.property)),
       MulAction.mem_stabilizer_iff.mpr (ofSubtype_apply_of_not_mem τ.val (by simp))⟩⟩
  left_inv σ := by
    apply Subtype.ext
    ext x
    by_cases hx : x ≠ u₀
    · lift x to {y : α // y ≠ u₀} using hx
      exact ofSubtype_apply_coe _ x
    · push Not at hx
      have hfix : σ.val u₀ = u₀ := MulAction.mem_stabilizer_iff.mp σ.property.2
      rw [hx, ofSubtype_apply_of_not_mem _ (by simp), hfix]
  right_inv τ :=
    Subtype.ext (Equiv.ext fun x ↦ Subtype.ext (ofSubtype_apply_coe τ.val x))
  map_mul' _ _ := Subtype.ext (Equiv.ext fun _ ↦ Subtype.ext rfl)

/-- Definitional characterization of `alternatingInfStabilizerMulEquiv` on underlying subtype
permutations. -/
theorem alternatingInfStabilizerMulEquiv_def (u₀ : α)
    (σ : ↥(alternatingGroup α ⊓ MulAction.stabilizer (Perm α) u₀)) :
    (alternatingInfStabilizerMulEquiv u₀ σ : Perm {x : α // x ≠ u₀}) =
      σ.val.subtypePerm (p := fun x ↦ x ≠ u₀) fun x ↦
        have hfix : σ.val u₀ = u₀ := MulAction.mem_stabilizer_iff.mp σ.property.2
        not_congr ⟨fun h ↦ σ.val.injective (h.trans hfix.symm), fun h ↦ h ▸ hfix⟩ := rfl

/-- Action of `alternatingInfStabilizerMulEquiv` on subtype elements `x : {x : α // x ≠ u₀}`. -/
@[simp, grind =]
theorem alternatingInfStabilizerMulEquiv_apply_coe (u₀ : α)
    (σ : ↥(alternatingGroup α ⊓ MulAction.stabilizer (Perm α) u₀)) (x : {y : α // y ≠ u₀}) :
    ((alternatingInfStabilizerMulEquiv u₀ σ : Perm {y : α // y ≠ u₀}) x : α) = σ.val x.val := rfl

/-- Inverse of `alternatingInfStabilizerMulEquiv` embeds `τ` via `Equiv.Perm.ofSubtype`. -/
@[simp, grind =]
theorem alternatingInfStabilizerMulEquiv_symm_coe (u₀ : α)
    (τ : ↥(alternatingGroup {x : α // x ≠ u₀})) :
    ((alternatingInfStabilizerMulEquiv u₀).symm τ : Perm α) = ofSubtype τ.val := rfl

end AlternatingGeneration

end Equiv.Perm
