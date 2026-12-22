module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Topology.Instances.CantorSet
public import TauCeti.SetTheory.Descriptive.EZero
public import TauCeti.Topology.Instances.CantorSpace

import Mathlib.Topology.LocallyConstant.Basic

/-!
# Shift Dynamics, Tail Equivalence, Coordinate Flips, and the Dyadic Odometer on Sequence Spaces

This module extends `TauCeti.Topology.Instances.CantorSpace` and
`Mathlib.Topology.Instances.CantorSet` with the topological dynamics of the one-sided shift,
tail equivalence $E_0$, the Boolean group of finite-support coordinate flips, the dyadic carry
odometer on $\{0, 1\}^{\mathbb{N}}$, and ternary word cylinders of the middle-third Cantor set:

1. **Head--tail splitting, one-sided shift, and tail equivalence**: `PiNat.shift`,
   `PiNat.headTail`, `PiNat.headTailHomeomorph`, `PiNat.TailEquiv`, shift-cylinder identities,
   unconditional continuity, surjectivity, openness, and quotient-map properties of `shift`
   (plus closedness over compact Hausdorff alphabets), and density of `PiNat.shiftPeriodicSet`.
2. **Tail equivalence $E_0$ and finite-support coordinate flips**: equivalence, equal-length prefix
   invariance, shift invariance, and orbit density of `PiNat.TailEquiv`, together with the
   involutive homeomorphisms `PiNat.flipSet S` on `ℕ → Bool`, their `symmDiff` group law, singleton
   agreement with `PiNat.flipAt`, and exact flip-orbit characterization of `TailEquiv`.
3. **Dyadic carry odometer and binary-prefix minimality**: the homeomorphism `PiNat.odometer` on
   `ℕ → Bool` with explicit conjugation inverse, carry action on $1^k 0 \frown x$, fixed-point
   freeness, modulo-$2^n$ progression of `PiNat.binaryPrefixVal`, cylinder visits within
   $2^{|w|}$ steps, and density of forward (`ℕ`) and two-sided (`ℤ`) orbits.
4. **Ternary Cantor word cylinders**: preimages `cantorWordCylinder` in `cantorSet`, clopenness,
   binary partition, extreme endpoints `cantorWordLeftEndpoint` and `cantorWordRightEndpoint`,
   exact $3^{-|w|}$ span, and closed-interval order bounds.

## Main declarations

- `PiNat.shift`, `PiNat.shift_def`, `PiNat.shift_apply`, `PiNat.headTail`, `PiNat.headTail_def`,
  `PiNat.headTail_zero`, `PiNat.headTail_succ`, `PiNat.headTail_eq_prependWord`,
  `PiNat.shift_headTail`, `PiNat.headTail_zero_shift`, `PiNat.TailEquiv`, `PiNat.tailEquiv_def`,
  `PiNat.tailEquiv_iff`, `PiNat.tailEquiv_iff_eventuallyEq`, `PiNat.tailEquivSetoid`,
  `PiNat.tailEquivSetoid_eq_germSetoid`, `PiNat.tailEquivSetoid_bool_eq_eZero`,
  `PiNat.tailEquiv_bool_iff_eZero`.
- `PiNat.headTailHomeomorph`, `PiNat.headTailHomeomorph_apply`,
  `PiNat.headTailHomeomorph_symm_apply`, `PiNat.shift_iterate_apply`,
  `PiNat.shift_prependWord_singleton`, `PiNat.shift_iterate_prependWord`,
  `PiNat.image_shift_wordCylinder_cons`, `PiNat.preimage_shift_wordCylinder`,
  `PiNat.continuous_shift`, `PiNat.shift_surjective`, `PiNat.isOpenMap_shift`,
  `PiNat.isQuotientMap_shift`, `PiNat.isClosedMap_shift`, `PiNat.shift_iterate_eq_self_iff`,
  `PiNat.shiftPeriodicSet`, `PiNat.mem_shiftPeriodicSet_iff`, `PiNat.dense_shiftPeriodicSet`,
  `PiNat.exists_mem_shiftPeriodicSet_bool`, `PiNat.exists_notMem_shiftPeriodicSet_bool`.
- `PiNat.tailEquiv_refl`, `PiNat.TailEquiv.symm`, `PiNat.TailEquiv.trans`,
  `PiNat.equivalence_tailEquiv`, `PiNat.tailEquiv_prependWord_of_length_eq`,
  `PiNat.tailEquiv_shift_iff`, `PiNat.dense_tailEquivClass`, `PiNat.flipSet`, `PiNat.flipSet_def`,
  `PiNat.flipSet_apply_of_mem`, `PiNat.flipSet_apply_of_notMem`, `PiNat.symm_flipSet`,
  `PiNat.flipSet_flipSet`, `PiNat.flipSet_involutive`, `PiNat.flipSet_empty`,
  `PiNat.flipSet_singleton`, `PiNat.flipSet_apply_flipSet`, `PiNat.flipSet_trans`,
  `PiNat.tailEquiv_bool_iff_exists_flipSet`, `PiNat.exists_tailEquiv_and_ne_bool`,
  `PiNat.exists_not_tailEquiv_bool`.
- `PiNat.odometer`, `PiNat.odometer_def`, `PiNat.odometer_symm_apply`, `PiNat.odometer_all_true`,
  `PiNat.odometer_apply_of_lt_find`, `PiNat.odometer_apply_find`,
  `PiNat.odometer_apply_of_find_lt`, `PiNat.odometer_prependWord_replicate_true_false`,
  `PiNat.odometer_ne_self`, `PiNat.binaryPrefixVal`, `PiNat.binaryPrefixVal_def`,
  `PiNat.binaryPrefixVal_zero`, `PiNat.binaryPrefixVal_succ`, `PiNat.binaryPrefixVal_lt`,
  `PiNat.binaryPrefixVal_eq_iff`, `PiNat.binaryPrefixVal_odometer_mod`,
  `PiNat.binaryPrefixVal_odometer_iterate_mod`,
  `PiNat.exists_lt_two_pow_odometer_iterate_mem_wordCylinder`,
  `PiNat.dense_range_odometer_iterate`, `PiNat.dense_range_odometer_zpow`.
- `cantorWordCylinder`, `cantorWordCylinder_def`, `mem_cantorWordCylinder_iff`,
  `cantorWordCylinder_nonempty`, `isClopen_cantorWordCylinder`,
  `disjoint_cantorWordCylinder_append_false_true`, `cantorWordCylinder_append_false_union_true`,
  `cantorWordLeftEndpoint`, `cantorWordLeftEndpoint_def`, `cantorWordRightEndpoint`,
  `cantorWordRightEndpoint_def`, `cantorWordLeftEndpoint_mem_cantorWordCylinder`,
  `cantorWordRightEndpoint_mem_cantorWordCylinder`, `coe_cantorWordRightEndpoint_sub_leftEndpoint`,
  `coe_cantorWordRightEndpoint_sub_leftEndpoint_zpow`,
  `coe_mem_Icc_endpoints_of_mem_cantorWordCylinder`.

## References

* A. N. Fletcher, *On the ternary Cantor set and Julia sets*, arXiv:2607.05265 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators
open Filter Set Function Topology

namespace PiNat

/-! ### Head--tail decomposition, one-sided shift, and tail equivalence -/

section ShiftSet

variable {α : Type*}

/-- The one-sided left shift on `ℕ → α`, sending a sequence `x` to `n ↦ x (n + 1)`. -/
def shift (x : ℕ → α) : ℕ → α := fun n ↦ x (n + 1)

/-- Definitional expansion of `PiNat.shift`. -/
theorem shift_def (x : ℕ → α) : shift x = fun n ↦ x (n + 1) := rfl

/-- Evaluation of `PiNat.shift` at coordinate `n`. -/
@[simp, grind =]
theorem shift_apply (x : ℕ → α) (n : ℕ) : shift x n = x (n + 1) := rfl

/-- The head--tail assembly map `α × (ℕ → α) → (ℕ → α)` placing `p.1` at coordinate `0` and
`p.2 n` at coordinate `n + 1`. -/
def headTail (p : α × (ℕ → α)) : ℕ → α
  | 0 => p.1
  | n + 1 => p.2 n

/-- Definitional expansion of `PiNat.headTail` via `Nat.casesOn`. -/
theorem headTail_def (p : α × (ℕ → α)) :
    headTail p = fun n ↦ Nat.casesOn n p.1 p.2 := by
  ext (_ | n) <;> rfl

/-- Coordinate `0` of `PiNat.headTail p` is the head `p.1`. -/
@[simp, grind =]
theorem headTail_zero (p : α × (ℕ → α)) : headTail p 0 = p.1 := rfl

/-- Coordinate `n + 1` of `PiNat.headTail p` is `p.2 n`. -/
@[simp, grind =]
theorem headTail_succ (p : α × (ℕ → α)) (n : ℕ) : headTail p (n + 1) = p.2 n := rfl

/-- Assembling `a` and `x` via `PiNat.headTail` agrees with `PiNat.prependWord [a] x`. -/
theorem headTail_eq_prependWord (a : α) (x : ℕ → α) :
    headTail (a, x) = prependWord [a] x := by
  ext (_ | n)
  · symm
    simpa using prependWord_apply_of_lt (w := [a]) (x := x) (n := 0) (by simp)
  · symm
    simpa [Nat.add_comm] using prependWord_apply_length_add [a] x n

/-- Shifting `PiNat.headTail (a, x)` recovers the tail sequence `x`. -/
@[simp, grind =]
theorem shift_headTail (a : α) (x : ℕ → α) : shift (headTail (a, x)) = x := by ext n; simp

/-- Reassembling the initial coordinate `x 0` with `PiNat.shift x` recovers `x`. -/
@[simp, grind =]
theorem headTail_zero_shift (x : ℕ → α) : headTail (x 0, shift x) = x := by ext (_ | n) <;> simp

/-- Iterating `PiNat.shift` `k` times translates coordinates by `k`. -/
@[simp, grind =]
theorem shift_iterate_apply (k : ℕ) (x : ℕ → α) (n : ℕ) :
    (shift^[k] x) n = x (n + k) := by
  induction k generalizing x n with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, shift_apply, Nat.add_assoc]

/-- Shifting a sequence with a prepended singleton word `[a]` drops `a`. -/
@[simp, grind =]
theorem shift_prependWord_singleton (a : α) (x : ℕ → α) :
    shift (prependWord [a] x) = x := by
  rw [← headTail_eq_prependWord, shift_headTail]

/-- Applying `PiNat.shift` `w.length` times to `PiNat.prependWord w x` recovers `x`. -/
@[simp, grind =]
theorem shift_iterate_prependWord (w : List α) (x : ℕ → α) :
    shift^[w.length] (prependWord w x) = x := by
  ext n
  rw [shift_iterate_apply, Nat.add_comm, prependWord_apply_length_add]

/-- The image of `PiNat.wordCylinder (a :: w)` under `PiNat.shift` is `PiNat.wordCylinder w`. -/
theorem image_shift_wordCylinder_cons (a : α) (w : List α) :
    shift '' wordCylinder (a :: w) = wordCylinder w := by
  have hcons : a :: w = [a] ++ w := rfl
  rw [hcons, ← range_prependWord, ← range_prependWord, ← range_comp]
  congr 1
  ext x
  rw [comp_apply, prependWord_append, shift_prependWord_singleton]

/-- The preimage of `PiNat.wordCylinder w` under `PiNat.shift` is the union of
`PiNat.wordCylinder (b :: w)` over all initial letters `b : α`. -/
theorem preimage_shift_wordCylinder (w : List α) :
    shift ⁻¹' wordCylinder w = ⋃ b : α, wordCylinder (b :: w) := by
  ext y
  simp only [mem_preimage, mem_iUnion]
  constructor
  · intro hy
    refine ⟨y 0, ?_⟩
    obtain ⟨x, hx⟩ := (range_prependWord w ▸ hy : shift y ∈ range (prependWord w))
    have hy_eq : prependWord (y 0 :: w) x = y := by
      change prependWord ([y 0] ++ w) x = y
      rw [prependWord_append, ← headTail_eq_prependWord, hx, headTail_zero_shift]
    have hmem := prependWord_mem_wordCylinder (y 0 :: w) x
    rwa [hy_eq] at hmem
  · rintro ⟨b, hb⟩
    rw [← image_shift_wordCylinder_cons b w]
    exact mem_image_of_mem shift hb

/-- The one-sided shift `PiNat.shift` is surjective for every alphabet `α` (including empty `α`). -/
theorem shift_surjective : Function.Surjective (shift : (ℕ → α) → ℕ → α) := by
  rcases isEmpty_or_nonempty α with hE | ⟨⟨a₀⟩⟩
  · exact fun y ↦ False.elim (IsEmpty.false (y 0))
  · exact fun y ↦ ⟨headTail (a₀, y), shift_headTail a₀ y⟩

/-- A sequence `x` is fixed by `shift^[p]` if and only if it is coordinatewise `p`-periodic. -/
theorem shift_iterate_eq_self_iff {p : ℕ} {x : ℕ → α} :
    shift^[p] x = x ↔ ∀ n, x (n + p) = x n := by
  simp [funext_iff]

/-- The set $\mathrm{Per}(\sigma) = \{x \in \alpha^{\mathbb{N}} \mid \exists p \ge 1,\;
\sigma^p(x) = x\}$ of shift-periodic sequences in `ℕ → α`. -/
def shiftPeriodicSet (α : Type*) : Set (ℕ → α) := {x | ∃ p ≥ 1, shift^[p] x = x}

/-- Membership characterization for `PiNat.shiftPeriodicSet`. -/
@[simp, grind =]
theorem mem_shiftPeriodicSet_iff {x : ℕ → α} :
    x ∈ shiftPeriodicSet α ↔ ∃ p ≥ 1, shift^[p] x = x := Iff.rfl

/-- Two sequences `x, y : ℕ → α` are tail-equivalent ($x \mathrel{E_0} y$) if they agree on all
coordinates from some threshold index `N` onward. -/
def TailEquiv (x y : ℕ → α) : Prop := ∃ N : ℕ, ∀ n ≥ N, x n = y n

/-- Definitional expansion of `PiNat.TailEquiv`. -/
theorem tailEquiv_def (x y : ℕ → α) :
    TailEquiv x y = ∃ N : ℕ, ∀ n ≥ N, x n = y n := rfl

/-- Unfolding equivalence for `PiNat.TailEquiv`. -/
@[grind =]
theorem tailEquiv_iff {x y : ℕ → α} :
    TailEquiv x y ↔ ∃ N : ℕ, ∀ n ≥ N, x n = y n := Iff.rfl

/-- Tail equivalence `PiNat.TailEquiv` is reflexive. -/
theorem tailEquiv_refl (x : ℕ → α) : TailEquiv x x := ⟨0, fun _ _ ↦ rfl⟩

/-- Tail equivalence `PiNat.TailEquiv` is symmetric. -/
theorem TailEquiv.symm {x y : ℕ → α} (h : TailEquiv x y) : TailEquiv y x := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun n hn ↦ (hN n hn).symm⟩

/-- Tail equivalence `PiNat.TailEquiv` is transitive. -/
theorem TailEquiv.trans {x y z : ℕ → α} (hxy : TailEquiv x y) (hyz : TailEquiv y z) :
    TailEquiv x z := by
  obtain ⟨N₁, hN₁⟩ := hxy
  obtain ⟨N₂, hN₂⟩ := hyz
  exact ⟨max N₁ N₂, fun n hn ↦
    (hN₁ n (le_of_max_le_left hn)).trans (hN₂ n (le_of_max_le_right hn))⟩

/-- Tail equivalence `PiNat.TailEquiv` is an equivalence relation on `ℕ → α`. -/
theorem equivalence_tailEquiv (α : Type*) : Equivalence (@TailEquiv α) :=
  ⟨tailEquiv_refl, TailEquiv.symm, TailEquiv.trans⟩

/-- Tail equivalence `PiNat.TailEquiv x y` coincides with eventual equality `x =ᶠ[atTop] y`. -/
theorem tailEquiv_iff_eventuallyEq {x y : ℕ → α} :
    TailEquiv x y ↔ x =ᶠ[atTop] y :=
  eventually_atTop.symm

/-- The `Setoid` on `ℕ → α` induced by tail equivalence `PiNat.TailEquiv`. -/
def tailEquivSetoid (α : Type*) : Setoid (ℕ → α) where
  r := TailEquiv
  iseqv := equivalence_tailEquiv α

/-- The underlying relation of `PiNat.tailEquivSetoid α` is `PiNat.TailEquiv`. -/
@[simp, grind =]
theorem tailEquivSetoid_r {x y : ℕ → α} :
    (tailEquivSetoid α).r x y ↔ TailEquiv x y := Iff.rfl

/-- `PiNat.tailEquivSetoid α` agrees with Mathlib's `Filter.germSetoid atTop α`. -/
theorem tailEquivSetoid_eq_germSetoid (α : Type*) :
    tailEquivSetoid α = Filter.germSetoid atTop α :=
  Setoid.ext fun _ _ ↦ tailEquiv_iff_eventuallyEq

/-- Prepending two words `v` and `w` of equal length to the same sequence `x` yields
tail-equivalent sequences. -/
theorem tailEquiv_prependWord_of_length_eq {v w : List α} (h : v.length = w.length)
    (x : ℕ → α) : TailEquiv (prependWord v x) (prependWord w x) := by
  refine ⟨v.length, fun n hn ↦ ?_⟩
  rw [prependWord_apply_of_le hn, prependWord_apply_of_le (h ▸ hn), h]

/-- Tail equivalence is invariant under `PiNat.shift` in both directions. -/
@[simp, grind =]
theorem tailEquiv_shift_iff {x y : ℕ → α} :
    TailEquiv (shift x) (shift y) ↔ TailEquiv x y := by
  refine ⟨fun ⟨N, hN⟩ ↦ ⟨N + 1, fun m hm ↦ ?_⟩,
    fun ⟨N, hN⟩ ↦ ⟨N, fun n hn ↦ hN (n + 1) (by omega)⟩⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact hN n (by omega)

end ShiftSet

/-- On Cantor space `ℕ → Bool`, `PiNat.TailEquiv x y` is equivalent to `TauCeti.eZero x y`. -/
theorem tailEquiv_bool_iff_eZero {x y : ℕ → Bool} :
    TailEquiv x y ↔ TauCeti.eZero x y :=
  tailEquiv_iff_eventuallyEq.trans TauCeti.eZero_iff.symm

/-- On Cantor space `ℕ → Bool`, `PiNat.tailEquivSetoid Bool` coincides with `TauCeti.eZero`. -/
@[simp]
theorem tailEquivSetoid_bool_eq_eZero :
    tailEquivSetoid Bool = TauCeti.eZero :=
  Setoid.ext fun _ _ ↦ tailEquiv_bool_iff_eZero

/-! ### Topological properties of the shift, product splitting, and orbit density -/

section ShiftTopology

section ImplicitAlpha
variable {α : Type*} [TopologicalSpace α]

/-- The one-sided shift `PiNat.shift` is continuous for the product topology on `ℕ → α`. -/
@[continuity, fun_prop]
theorem continuous_shift : Continuous (shift : (ℕ → α) → ℕ → α) :=
  continuous_pi fun n ↦ continuous_apply (n + 1)

/-- The head--tail map `PiNat.headTail` is continuous for the product topology. -/
@[continuity, fun_prop]
theorem continuous_headTail : Continuous (headTail : α × (ℕ → α) → ℕ → α) :=
  continuous_pi fun | 0 => continuous_fst | n + 1 => (continuous_apply n).comp continuous_snd

end ImplicitAlpha

/-- The canonical head--tail homeomorphism $\eta_\alpha : \alpha \times \alpha^{\mathbb{N}}
\simeq_{\mathrm{top}} \alpha^{\mathbb{N}}$ with inverse $x \mapsto (x(0), \sigma(x))$. -/
def headTailHomeomorph (α : Type*) [TopologicalSpace α] : α × (ℕ → α) ≃ₜ (ℕ → α) where
  toFun := headTail
  invFun x := (x 0, shift x)
  left_inv p := Prod.ext rfl (shift_headTail p.1 p.2)
  right_inv := headTail_zero_shift
  continuous_toFun := continuous_headTail
  continuous_invFun := (continuous_apply 0).prodMk continuous_shift

section ImplicitAlphaLemmas
variable {α : Type*} [TopologicalSpace α]

/-- Forward evaluation of `PiNat.headTailHomeomorph`. -/
@[simp, grind =]
theorem headTailHomeomorph_apply (p : α × (ℕ → α)) :
    headTailHomeomorph α p = headTail p := rfl

/-- Inverse evaluation of `PiNat.headTailHomeomorph`. -/
@[simp, grind =]
theorem headTailHomeomorph_symm_apply (x : ℕ → α) :
    (headTailHomeomorph α).symm x = (x 0, shift x) := rfl

/-- The one-sided shift `PiNat.shift` is an open map on `ℕ → α` for every topological space `α`. -/
theorem isOpenMap_shift : IsOpenMap (shift : (ℕ → α) → ℕ → α) :=
  isOpenMap_snd.comp (headTailHomeomorph α).symm.isOpenMap

/-- The one-sided shift `PiNat.shift` is a topological quotient map on `ℕ → α`. -/
theorem isQuotientMap_shift : Topology.IsQuotientMap (shift : (ℕ → α) → ℕ → α) :=
  isOpenMap_shift.isQuotientMap continuous_shift shift_surjective

/-- Over a compact Hausdorff alphabet `α`, the one-sided shift `PiNat.shift` is a closed map. -/
theorem isClosedMap_shift [CompactSpace α] [T2Space α] :
    IsClosedMap (shift : (ℕ → α) → ℕ → α) :=
  continuous_shift.isClosedMap

/-- The set `PiNat.shiftPeriodicSet α` of shift-periodic points is dense in `ℕ → α` for every
topological space `α`. -/
theorem dense_shiftPeriodicSet : Dense (shiftPeriodicSet α) := by
  rw [dense_iff_inter_open]
  intro W hW ⟨z, hz⟩
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hW z hz
  let p : ℕ := 1 + I.sup id
  have hp1 : p ≥ 1 := Nat.le_add_right 1 _
  let x : ℕ → α := fun n ↦ z (n % p)
  refine ⟨x, hIu fun i hi ↦ ?_, p, hp1, ?_⟩
  · have hi_lt : i < p := Nat.lt_one_add_iff.mpr (Finset.le_sup (f := id) hi)
    simpa only [x, Nat.mod_eq_of_lt hi_lt] using (hu i hi).2
  · rw [shift_iterate_eq_self_iff]
    intro n
    simp [x, Nat.add_mod_right]

/-- Every tail-equivalence class $\{y \in \alpha^{\mathbb{N}} \mid x \mathrel{E_0} y\}$ is dense
in `ℕ → α` for every topological space `α`. -/
theorem dense_tailEquivClass (x : ℕ → α) : Dense {y : ℕ → α | TailEquiv x y} := by
  rw [dense_iff_inter_open]
  intro W hW ⟨z, hz⟩
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hW z hz
  let y : ℕ → α := fun n ↦ if n ∈ I then z n else x n
  refine ⟨y, hIu fun i hi ↦ ?_, 1 + I.sup id, fun n hn ↦ ?_⟩
  · have hi' : i ∈ I := hi
    have hyi : y i = z i := ite_eq_left hi'
    rw [hyi]
    exact (hu i hi).2
  · have hn_not : n ∉ I := fun hmem ↦ by
      have hle : n ≤ I.sup id := Finset.le_sup (f := id) hmem
      omega
    exact (ite_eq_right hn_not : y n = x n).symm

end ImplicitAlphaLemmas

end ShiftTopology

/-! ### Finite-support coordinate flips on Cantor space -/

section FlipSet

/-- Non-vacuity witness: Cantor space `ℕ → Bool` contains shift-periodic sequences. -/
theorem exists_mem_shiftPeriodicSet_bool : ∃ x : ℕ → Bool, x ∈ shiftPeriodicSet Bool :=
  ⟨fun _ ↦ false, 1, le_rfl, rfl⟩

/-- Non-vacuity witness: Cantor space `ℕ → Bool` contains non-periodic sequences. -/
theorem exists_notMem_shiftPeriodicSet_bool : ∃ x : ℕ → Bool, x ∉ shiftPeriodicSet Bool := by
  refine ⟨prependWord [true] fun _ ↦ false, ?_⟩
  rintro ⟨p, hp, hper⟩
  have hp0 := shift_iterate_eq_self_iff.mp hper 0
  have h0 : prependWord [true] (fun _ ↦ false) 0 = true := by
    simpa using prependWord_apply_of_lt (w := [true]) (x := fun _ ↦ false) (n := 0) (by simp)
  have hp_val : prependWord [true] (fun _ ↦ false) (0 + p) = false := by
    rw [prependWord_apply_of_le (by simp; omega)]
  rw [h0, hp_val] at hp0
  exact Bool.false_ne_true hp0

/-- The finite-support coordinate-flip homeomorphism $\Phi_S$ of Cantor space `ℕ → Bool`,
negating coordinates in `S : Finset ℕ` and leaving coordinates outside `S` unchanged. -/
def flipSet (S : Finset ℕ) : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun x n := if n ∈ S then !x n else x n
  invFun x n := if n ∈ S then !x n else x n
  left_inv x := by ext n; by_cases hn : n ∈ S <;> simp [hn]
  right_inv x := by ext n; by_cases hn : n ∈ S <;> simp [hn]
  continuous_toFun := continuous_pi fun n ↦ by fun_prop
  continuous_invFun := continuous_pi fun n ↦ by fun_prop

/-- Definitional expansion of `PiNat.flipSet`. -/
theorem flipSet_def (S : Finset ℕ) (x : ℕ → Bool) :
    flipSet S x = fun n ↦ if n ∈ S then !x n else x n := rfl

/-- At a coordinate `n ∈ S`, `PiNat.flipSet S` negates `x n`. -/
@[simp, grind =]
theorem flipSet_apply_of_mem {S : Finset ℕ} {n : ℕ} (hn : n ∈ S) (x : ℕ → Bool) :
    flipSet S x n = !x n := ite_eq_left hn

/-- At a coordinate `n ∉ S`, `PiNat.flipSet S` leaves `x n` unchanged. -/
@[simp, grind =]
theorem flipSet_apply_of_notMem {S : Finset ℕ} {n : ℕ} (hn : n ∉ S) (x : ℕ → Bool) :
    flipSet S x n = x n := ite_eq_right hn

/-- Every finite-support flip homeomorphism `PiNat.flipSet S` is self-inverse. -/
@[simp, grind =]
theorem symm_flipSet (S : Finset ℕ) : (flipSet S).symm = flipSet S := rfl

/-- Applying `PiNat.flipSet S` twice returns the original sequence. -/
@[simp, grind =]
theorem flipSet_flipSet (S : Finset ℕ) (x : ℕ → Bool) :
    flipSet S (flipSet S x) = x := (flipSet S).symm_apply_apply x

/-- Every `PiNat.flipSet S` is an involution on `ℕ → Bool`. -/
theorem flipSet_involutive (S : Finset ℕ) : Involutive (flipSet S) := flipSet_flipSet S

/-- Flipping the empty set of coordinates is the identity homeomorphism on `ℕ → Bool`. -/
@[simp, grind =]
theorem flipSet_empty : flipSet ∅ = Homeomorph.refl (ℕ → Bool) := by ext x n; simp

/-- Flipping a singleton `{n}` agrees with the single-coordinate flip `PiNat.flipAt n`. -/
theorem flipSet_singleton (n : ℕ) : flipSet {n} = flipAt n := by
  ext x m; rcases eq_or_ne m n with rfl | hne <;> simp [*]

/-- Pointwise Boolean group law: applying `flipSet S` after `flipSet T` flips `symmDiff S T`. -/
@[simp, grind =]
theorem flipSet_apply_flipSet (S T : Finset ℕ) (x : ℕ → Bool) :
    flipSet S (flipSet T x) = flipSet (symmDiff S T) x := by
  ext n; by_cases hS : n ∈ S <;> by_cases hT : n ∈ T <;> simp [Finset.mem_symmDiff, hS, hT]

/-- Composition `(flipSet S).trans (flipSet T)` equals `flipSet (symmDiff S T)`. -/
@[simp, grind =]
theorem flipSet_trans (S T : Finset ℕ) :
    (flipSet S).trans (flipSet T) = flipSet (symmDiff S T) := by
  ext x n
  rw [Homeomorph.trans_apply, flipSet_apply_flipSet, symmDiff_comm]

/-- Two binary sequences in `ℕ → Bool` are tail-equivalent if and only if one is obtained from the
other by flipping a finite set of coordinates via `PiNat.flipSet`. -/
theorem tailEquiv_bool_iff_exists_flipSet {x y : ℕ → Bool} :
    TailEquiv x y ↔ ∃ S : Finset ℕ, flipSet S x = y := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨(Finset.range N).filter (fun n ↦ x n ≠ y n), ?_⟩
    ext n
    by_cases hn : n < N
    · by_cases hxy : x n = y n
      · simp [Finset.mem_filter, hn, hxy]
      · have hnot : (!x n) = y n := by cases hx : x n <;> cases hy : y n <;> simp_all
        have hmem : n ∈ (Finset.range N).filter (fun n ↦ x n ≠ y n) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hxy⟩
        rw [flipSet_apply_of_mem hmem, hnot]
    · have hnot_mem : n ∉ (Finset.range N).filter (fun n ↦ x n ≠ y n) := by
        simp [Finset.mem_filter, hn]
      rw [flipSet_apply_of_notMem hnot_mem, hN n (Nat.le_of_not_lt hn)]
  · rintro ⟨S, rfl⟩
    refine ⟨1 + S.sup id, fun n hn ↦ ?_⟩
    have hn_not : n ∉ S := fun hmem ↦ by
      have hle : n ≤ S.sup id := Finset.le_sup (f := id) hmem
      omega
    exact (flipSet_apply_of_notMem hn_not x).symm

/-- Non-vacuity witness: distinct binary sequences can be tail-equivalent. -/
theorem exists_tailEquiv_and_ne_bool : ∃ x y : ℕ → Bool, TailEquiv x y ∧ x ≠ y :=
  ⟨fun _ ↦ false, flipAt 0 (fun _ ↦ false),
    (flipSet_singleton 0 ▸ tailEquiv_bool_iff_exists_flipSet.mpr ⟨{0}, rfl⟩),
    fun h ↦ by have h0 := congrFun h 0; simp at h0⟩

/-- Non-vacuity witness: Cantor space `ℕ → Bool` contains non-tail-equivalent pairs. -/
theorem exists_not_tailEquiv_bool : ∃ x y : ℕ → Bool, ¬ TailEquiv x y :=
  ⟨fun _ ↦ false, fun _ ↦ true, fun ⟨N, hN⟩ ↦ Bool.false_ne_true (hN N le_rfl)⟩

end FlipSet

/-! ### The dyadic carry odometer and binary-prefix minimality -/

section Odometer

private theorem continuous_odometerAux :
    Continuous (fun (x : ℕ → Bool) (n : ℕ) ↦ if ∀ i < n, x i = true then !x n else x n) := by
  refine continuous_pi fun n ↦ ?_
  refine IsLocallyConstant.continuous <| (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
  filter_upwards [(isOpen_cylinder _ x (n + 1)).mem_nhds (self_mem_cylinder x (n + 1))] with z hz
  have hzx : ∀ i < n + 1, z i = x i := fun i hi ↦ mem_cylinder_iff.mp hz i hi
  have hall_iff : (∀ i < n, z i = true) ↔ (∀ i < n, x i = true) :=
    ⟨fun h i hi ↦ (hzx i (Nat.lt_succ_of_lt hi)).symm.trans (h i hi),
     fun h i hi ↦ (hzx i (Nat.lt_succ_of_lt hi)).trans (h i hi)⟩
  by_cases hx : ∀ i < n, x i = true
  · change (if ∀ i < n, z i = true then !z n else z n) =
      if ∀ i < n, x i = true then !x n else x n
    rw [ite_eq_left (hall_iff.mpr hx), ite_eq_left hx, hzx n (Nat.lt_succ_self n)]
  · change (if ∀ i < n, z i = true then !z n else z n) =
      if ∀ i < n, x i = true then !x n else x n
    rw [ite_eq_right (hall_iff.not.mpr hx), ite_eq_right hx, hzx n (Nat.lt_succ_self n)]

private theorem odometerAux_left_inv (x : ℕ → Bool) :
    (fun n ↦ !(if ∀ i < n, (!(if ∀ j < i, x j = true then !x i else x i)) = true
      then !(!(if ∀ j < n, x j = true then !x n else x n))
      else !(if ∀ j < n, x j = true then !x n else x n))) = x := by
  ext n
  change (!(if ∀ i < n, (!(if ∀ j < i, x j = true then !x i else x i)) = true
      then !(!(if ∀ j < n, x j = true then !x n else x n))
      else !(if ∀ j < n, x j = true then !x n else x n))) = x n
  by_cases hn : ∀ i < n, x i = true
  · have h_step_lt : ∀ i < n, (!(if ∀ j < i, x j = true then !x i else x i)) = true := by
      intro i hi
      rw [ite_eq_left (fun j hj ↦ hn j (lt_trans hj hi)), hn i hi]
      rfl
    rw [ite_eq_left h_step_lt, ite_eq_left hn]; simp
  · push Not at hn
    obtain ⟨k, hkn, hxk⟩ := hn
    have hxk_false : x k = false := by cases h : x k <;> simp_all
    have hex : ∃ m, x m = false := ⟨k, hxk_false⟩
    let k₀ := Nat.find hex
    have hk₀_lt : k₀ < n := lt_of_le_of_lt (Nat.find_min' hex hxk_false) hkn
    have hk₀_spec : x k₀ = false := Nat.find_spec hex
    have hk₀_min : ∀ j < k₀, x j = true := fun j hj ↦ by
      have := Nat.find_min hex hj
      cases hxj : x j <;> simp_all
    have hnot_all : ¬ ∀ i < n, (!(if ∀ j < i, x j = true then !x i else x i)) = true := by
      intro hall
      have hk₀_val := hall k₀ hk₀_lt
      rw [ite_eq_left hk₀_min, hk₀_spec] at hk₀_val
      simp at hk₀_val
    have hnot_orig : ¬ ∀ j < n, x j = true := fun hall ↦ by
      have := hall k₀ hk₀_lt; simp [hk₀_spec] at this
    rw [ite_eq_right hnot_all, ite_eq_right hnot_orig]; simp

/-- The dyadic carry odometer homeomorphism $\tau : \{0, 1\}^{\mathbb{N}} \simeq_{\mathrm{top}}
\{0, 1\}^{\mathbb{N}}$, sending the all-`true` sequence to all-`false` and, at any sequence with
least `false` index $k_0$, setting coordinates $< k_0$ to `false`, coordinate $k_0$ to `true`, and
leaving coordinates $> k_0$ unchanged, with inverse $x \mapsto (n \mapsto \neg \tau(\neg x)(n))$. -/
def odometer : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun x n := if ∀ i < n, x i = true then !x n else x n
  invFun x n := !(if ∀ i < n, (!x i) = true then !(!x n) else !x n)
  left_inv x := by exact odometerAux_left_inv x
  right_inv x := by
    ext n
    have h := congrFun (odometerAux_left_inv (fun k ↦ !x k)) n
    exact Bool.not_inj_iff.mp (by simpa using h)
  continuous_toFun := by exact continuous_odometerAux
  continuous_invFun := by
    have hneg : Continuous (fun x : ℕ → Bool ↦ fun m ↦ !x m) :=
      continuous_pi fun m ↦ by fun_prop
    exact hneg.comp (continuous_odometerAux.comp hneg)

/-- Coordinatewise carry formula for `PiNat.odometer`: coordinate `n` is negated iff all preceding
coordinates `i < n` equal `true`. -/
theorem odometer_def (x : ℕ → Bool) (n : ℕ) :
    odometer x n = if ∀ i < n, x i = true then !x n else x n := rfl

/-- Explicit conjugation formula for the inverse homeomorphism `PiNat.odometer.symm`. -/
@[simp, grind =]
theorem odometer_symm_apply (x : ℕ → Bool) (n : ℕ) :
    odometer.symm x n = !(odometer (fun m ↦ !x m) n) := rfl

/-- The dyadic odometer sends the constant-`true` sequence $1^\infty$ to $0^\infty$. -/
@[simp, grind =]
theorem odometer_all_true : odometer (fun _ ↦ true) = fun _ ↦ false := by
  ext n; simp [odometer_def]

/-- Below the least `false` coordinate `Nat.find h`, `PiNat.odometer x` resets coordinates to
`false`. -/
theorem odometer_apply_of_lt_find {x : ℕ → Bool} (h : ∃ k, x k = false) {n : ℕ}
    (hn : n < Nat.find h) : odometer x n = false := by
  have hall : ∀ i < n, x i = true := fun i hi ↦ by
    have := Nat.find_min h (lt_trans hi hn)
    cases hxi : x i <;> simp_all
  have hxn : x n = true := by
    have := Nat.find_min h hn
    cases hxn' : x n <;> simp_all
  rw [odometer_def, ite_eq_left hall, hxn]; rfl

/-- At the least `false` coordinate `Nat.find h`, `PiNat.odometer x` flips `false` to `true`. -/
theorem odometer_apply_find {x : ℕ → Bool} (h : ∃ k, x k = false) :
    odometer x (Nat.find h) = true := by
  have hall : ∀ i < Nat.find h, x i = true := fun i hi ↦ by
    have := Nat.find_min h hi
    cases hxi : x i <;> simp_all
  rw [odometer_def, ite_eq_left hall, Nat.find_spec h]; rfl

/-- Strictly above the least `false` coordinate `Nat.find h`, `PiNat.odometer x` leaves coordinates
unchanged. -/
theorem odometer_apply_of_find_lt {x : ℕ → Bool} (h : ∃ k, x k = false) {n : ℕ}
    (hn : Nat.find h < n) : odometer x n = x n := by
  have hnot : ¬ ∀ i < n, x i = true := fun hall ↦ by
    have := hall (Nat.find h) hn; simp [Nat.find_spec h] at this
  rw [odometer_def, ite_eq_right hnot]

/-- Carry rule $\tau(1^k 0 \frown x) = 0^k 1 \frown x$ for `PiNat.odometer`. -/
@[grind =]
theorem odometer_prependWord_replicate_true_false (k : ℕ) (x : ℕ → Bool) :
    odometer (prependWord (List.replicate k true ++ [false]) x) =
      prependWord (List.replicate k false ++ [true]) x := by
  have hy_lt : ∀ i < k, prependWord (List.replicate k true ++ [false]) x i = true :=
    fun i hi ↦ by
      have hlen : i < (List.replicate k true ++ [false]).length := by simp; omega
      rw [prependWord_apply_of_lt hlen, List.getElem_append_left (by simp [hi]),
        List.getElem_replicate]
  have hy_k : prependWord (List.replicate k true ++ [false]) x k = false := by
    have hlen : k < (List.replicate k true ++ [false]).length := by simp
    rw [prependWord_apply_of_lt hlen, List.getElem_append_right (by simp)]; simp
  ext n
  rcases lt_trichotomy n k with hlt | heq | hgt
  · rw [odometer_def, ite_eq_left (fun i hi ↦ hy_lt i (lt_trans hi hlt)), hy_lt n hlt]
    have hlen : n < (List.replicate k false ++ [true]).length := by simp; omega
    rw [prependWord_apply_of_lt hlen, List.getElem_append_left (by simp [hlt]),
      List.getElem_replicate]
    rfl
  · subst heq
    rw [odometer_def, ite_eq_left hy_lt, hy_k]
    have hlen : n < (List.replicate n false ++ [true]).length := by simp
    rw [prependWord_apply_of_lt hlen, List.getElem_append_right (by simp)]; simp
  · have hnot : ¬ ∀ i < n, prependWord (List.replicate k true ++ [false]) x i = true :=
      fun hall ↦ by have := hall k hgt; simp [hy_k] at this
    rw [odometer_def, ite_eq_right hnot,
      prependWord_apply_of_le (by simp; omega), prependWord_apply_of_le (by simp; omega)]
    simp

/-- The dyadic odometer `PiNat.odometer` has no fixed points on `ℕ → Bool`. -/
theorem odometer_ne_self (x : ℕ → Bool) : odometer x ≠ x :=
  fun h ↦ by have h0 := congrFun h 0; simp [odometer_def] at h0

/-- The level-`n` binary prefix value $\nu_n(x) = \sum_{i=0}^{n-1} x(i)\,2^i$ of `x : ℕ → Bool`. -/
def binaryPrefixVal (n : ℕ) (x : ℕ → Bool) : ℕ :=
  ∑ i ∈ Finset.range n, (cond (x i) 1 0) * 2 ^ i

/-- Definitional expansion of `PiNat.binaryPrefixVal`. -/
theorem binaryPrefixVal_def (n : ℕ) (x : ℕ → Bool) :
    binaryPrefixVal n x = ∑ i ∈ Finset.range n, (cond (x i) 1 0) * 2 ^ i := rfl

/-- At level `0`, `PiNat.binaryPrefixVal 0 x` vanishes. -/
@[simp, grind =]
theorem binaryPrefixVal_zero (x : ℕ → Bool) : binaryPrefixVal 0 x = 0 := by simp [binaryPrefixVal]

/-- Step recurrence for `PiNat.binaryPrefixVal` at `n + 1`. -/
@[simp, grind =]
theorem binaryPrefixVal_succ (n : ℕ) (x : ℕ → Bool) :
    binaryPrefixVal (n + 1) x = binaryPrefixVal n x + (cond (x n) 1 0) * 2 ^ n :=
  Finset.sum_range_succ _ n

/-- Every level-`n` binary prefix value lies strictly below `2 ^ n`. -/
theorem binaryPrefixVal_lt (n : ℕ) (x : ℕ → Bool) : binaryPrefixVal n x < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [binaryPrefixVal_succ, pow_succ]; cases x n <;> simp <;> omega

/-- Two binary sequences have the same level-`n` binary prefix value if and only if they agree on
all coordinates `< n`. -/
theorem binaryPrefixVal_eq_iff {n : ℕ} {x y : ℕ → Bool} :
    binaryPrefixVal n x = binaryPrefixVal n y ↔ ∀ i < n, x i = y i := by
  refine ⟨fun h ↦ ?_, fun h ↦ Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.mp hi)]⟩
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [binaryPrefixVal_succ, binaryPrefixVal_succ] at h
    have hlt_x := binaryPrefixVal_lt n x
    have hlt_y := binaryPrefixVal_lt n y
    have hxn : x n = y n := by
      cases hx : x n <;> cases hy : y n
      · rfl
      · simp [hx, hy] at h; omega
      · simp [hx, hy] at h; omega
      · rfl
    have hpre : binaryPrefixVal n x = binaryPrefixVal n y := by rw [hxn] at h; omega
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih hpre i hlt
    · exact hxn

/-- Applying `PiNat.odometer` increments `PiNat.binaryPrefixVal n` by `1` modulo `2 ^ n`. -/
theorem binaryPrefixVal_odometer_mod (n : ℕ) (x : ℕ → Bool) :
    binaryPrefixVal n (odometer x) ≡ binaryPrefixVal n x + 1 [MOD 2 ^ n] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    by_cases hall : ∀ i < n, x i = true
    · have hval : binaryPrefixVal n x = 2 ^ n - 1 := by
        have hsum : ∀ k, (∀ i < k, x i = true) → binaryPrefixVal k x + 1 = 2 ^ k := by
          intro k hk
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [binaryPrefixVal_succ, hk k (Nat.lt_succ_self k), pow_succ]
            have := ihk fun i hi ↦ hk i (Nat.lt_succ_of_lt hi)
            simp at ⊢; omega
        have := hsum n hall; omega
      have hodom_zero : binaryPrefixVal n (odometer x) = 0 := by
        rw [binaryPrefixVal_def]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi_lt : i < n := Finset.mem_range.mp hi
        rw [odometer_def, ite_eq_left (fun j hj ↦ hall j (lt_trans hj hi_lt)), hall i hi_lt]; simp
      rw [binaryPrefixVal_succ, binaryPrefixVal_succ, hodom_zero, hval,
        odometer_def, ite_eq_left hall]
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      cases hxn : x n
      · simp only [Bool.not_false, Bool.cond_true, Bool.cond_false, one_mul, zero_mul,
          zero_add, add_zero]
        rw [show 2 ^ n - 1 + 1 = 2 ^ n by omega]
      · simp only [Bool.not_true, Bool.cond_false, Bool.cond_true, zero_mul, one_mul,
          add_zero, pow_succ]
        rw [show 2 ^ n - 1 + 2 ^ n + 1 = 2 ^ n * 2 by omega]
        change 0 % (2 ^ n * 2) = (2 ^ n * 2) % (2 ^ n * 2); simp
    · have hlt_x : binaryPrefixVal n x + 1 < 2 ^ n := by
        push Not at hall
        obtain ⟨k, hkn, hxk⟩ := hall
        have hxk_false : x k = false := by cases h : x k <;> simp_all
        have hgap : ∀ m, k < m → binaryPrefixVal m x + 2 ^ k < 2 ^ m := by
          intro m hkm
          induction m with
          | zero => omega
          | succ m ihm =>
            rw [binaryPrefixVal_succ, pow_succ]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with hk_lt | rfl
            · have := ihm hk_lt; cases x m <;> simp <;> omega
            · simp [hxk_false]; have := binaryPrefixVal_lt k x; omega
        have := hgap n hkn
        have := Nat.one_le_pow k 2 (by omega)
        omega
      have hexact : binaryPrefixVal n (odometer x) = binaryPrefixVal n x + 1 := by
        change binaryPrefixVal n (odometer x) % 2 ^ n = (binaryPrefixVal n x + 1) % 2 ^ n at ih
        rwa [Nat.mod_eq_of_lt (binaryPrefixVal_lt n (odometer x)), Nat.mod_eq_of_lt hlt_x] at ih
      rw [binaryPrefixVal_succ, binaryPrefixVal_succ, hexact, odometer_def, ite_eq_right hall]
      rw [show binaryPrefixVal n x + 1 + cond (x n) 1 0 * 2 ^ n =
          binaryPrefixVal n x + cond (x n) 1 0 * 2 ^ n + 1 by omega]

/-- Iterating `PiNat.odometer` `m` times advances `binaryPrefixVal n` by `m` modulo `2 ^ n`. -/
theorem binaryPrefixVal_odometer_iterate_mod (n m : ℕ) (x : ℕ → Bool) :
    binaryPrefixVal n ((odometer^[m]) x) ≡ binaryPrefixVal n x + m [MOD 2 ^ n] := by
  induction m with
  | zero => simp [Nat.ModEq]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← Nat.add_assoc]
    exact (binaryPrefixVal_odometer_mod n ((odometer^[m]) x)).trans (ih.add_right 1)

/-- From any starting point `x : ℕ → Bool`, the forward orbit under `PiNat.odometer` visits every
word cylinder `PiNat.wordCylinder w` within fewer than `2 ^ w.length` steps. -/
theorem exists_lt_two_pow_odometer_iterate_mem_wordCylinder (x : ℕ → Bool) (w : List Bool) :
    ∃ m < 2 ^ w.length, (odometer^[m]) x ∈ wordCylinder w := by
  let n := w.length
  let y := prependWord w (fun _ ↦ false)
  have hx_lt : binaryPrefixVal n x < 2 ^ n := binaryPrefixVal_lt n x
  have hy_lt : binaryPrefixVal n y < 2 ^ n := binaryPrefixVal_lt n y
  have hpow_pos : 0 < 2 ^ n := Nat.pos_of_ne_zero (by positivity)
  let m := (2 ^ n + binaryPrefixVal n y - binaryPrefixVal n x) % 2 ^ n
  refine ⟨m, Nat.mod_lt _ hpow_pos, ?_⟩
  have hm_mod : (binaryPrefixVal n x + m) % 2 ^ n = binaryPrefixVal n y := by
    have h1 : Nat.ModEq (2 ^ n) m (2 ^ n + binaryPrefixVal n y - binaryPrefixVal n x) :=
      Nat.mod_modEq _ _
    have h2 : Nat.ModEq (2 ^ n) (binaryPrefixVal n x + m) (2 ^ n + binaryPrefixVal n y) := by
      have hadd := h1.add_left (binaryPrefixVal n x)
      rwa [show binaryPrefixVal n x + (2 ^ n + binaryPrefixVal n y - binaryPrefixVal n x) =
          2 ^ n + binaryPrefixVal n y by omega] at hadd
    change (binaryPrefixVal n x + m) % 2 ^ n = (2 ^ n + binaryPrefixVal n y) % 2 ^ n at h2
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hy_lt]
  have hval_eq : binaryPrefixVal n ((odometer^[m]) x) = binaryPrefixVal n y := by
    have hiter := binaryPrefixVal_odometer_iterate_mod n m x
    change binaryPrefixVal n ((odometer^[m]) x) % 2 ^ n = (binaryPrefixVal n x + m) % 2 ^ n at hiter
    rwa [Nat.mod_eq_of_lt (binaryPrefixVal_lt n _), hm_mod] at hiter
  have hcoords := binaryPrefixVal_eq_iff.mp hval_eq
  rw [mem_wordCylinder_iff]
  intro i hi
  rw [hcoords i hi]
  exact prependWord_apply_of_lt hi

/-- Minimality of the forward orbit: for every `x : ℕ → Bool`, the forward `ℕ`-orbit
`{(odometer^[m]) x | m : ℕ}` is dense in Cantor space `ℕ → Bool`. -/
theorem dense_range_odometer_iterate (x : ℕ → Bool) :
    Dense (range fun m : ℕ ↦ (odometer^[m]) x) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨z, hz⟩
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hU z hz
  let n : ℕ := 1 + I.sup id
  obtain ⟨m, -, hm⟩ := exists_lt_two_pow_odometer_iterate_mem_wordCylinder x (res z n).reverse
  have hm_cyl : (odometer^[m]) x ∈ cylinder z n := by simpa using hm
  refine ⟨(odometer^[m]) x, hIu fun i hi ↦ ?_, ⟨m, rfl⟩⟩
  rw [mem_cylinder_iff.mp hm_cyl i (Nat.lt_one_add_iff.mpr (Finset.le_sup (f := id) hi))]
  exact (hu i hi).2

/-- Minimality of the two-sided `ℤ`-orbit: for every `x : ℕ → Bool`, the `ℤ`-orbit
`{(odometer.toEquiv ^ k) x | k : ℤ}` is dense in Cantor space `ℕ → Bool`. -/
theorem dense_range_odometer_zpow (x : ℕ → Bool) :
    Dense (range fun k : ℤ ↦ ((odometer.toEquiv ^ k) x)) := by
  refine (dense_range_odometer_iterate x).mono ?_
  rintro _ ⟨m, rfl⟩
  exact ⟨(m : ℤ), by simp [Equiv.Perm.coe_pow]⟩

end Odometer

end PiNat

/-! ### Ternary Cantor word cylinders and exact $3^{-|w|}$ span -/

section TernaryCantor

/-- The ternary Cantor word cylinder $K_w = h_{\mathcal{C}}^{-1}(C_w) \subseteq \mathcal{C}$
consisting of points in `cantorSet` whose canonical binary coding starts with `w : List Bool`. -/
noncomputable def cantorWordCylinder (w : List Bool) : Set cantorSet :=
  cantorSetHomeomorphNatToBool ⁻¹' PiNat.wordCylinder w

/-- Definitional expansion of `cantorWordCylinder`. -/
theorem cantorWordCylinder_def (w : List Bool) :
    cantorWordCylinder w = cantorSetHomeomorphNatToBool ⁻¹' PiNat.wordCylinder w := rfl

/-- Membership in `cantorWordCylinder w` holds iff `cantorSetHomeomorphNatToBool t` lies in
`PiNat.wordCylinder w`. -/
@[simp, grind =]
theorem mem_cantorWordCylinder_iff {w : List Bool} {t : cantorSet} :
    t ∈ cantorWordCylinder w ↔ cantorSetHomeomorphNatToBool t ∈ PiNat.wordCylinder w := Iff.rfl

/-- Every ternary Cantor word cylinder `cantorWordCylinder w` is nonempty. -/
theorem cantorWordCylinder_nonempty (w : List Bool) : (cantorWordCylinder w).Nonempty := by
  obtain ⟨x, hx⟩ := PiNat.wordCylinder_nonempty (α := Bool) w
  exact ⟨cantorSetHomeomorphNatToBool.symm x, by simp [hx]⟩

/-- Every ternary Cantor word cylinder `cantorWordCylinder w` is clopen in `cantorSet`. -/
theorem isClopen_cantorWordCylinder (w : List Bool) : IsClopen (cantorWordCylinder w) :=
  (PiNat.isClopen_wordCylinder w).preimage cantorSetHomeomorphNatToBool.continuous

/-- The two one-bit extensions `cantorWordCylinder (w ++ [false])` and
`cantorWordCylinder (w ++ [true])` are disjoint. -/
theorem disjoint_cantorWordCylinder_append_false_true (w : List Bool) :
    Disjoint (cantorWordCylinder (w ++ [false])) (cantorWordCylinder (w ++ [true])) := by
  refine Disjoint.preimage cantorSetHomeomorphNatToBool ?_
  rw [PiNat.disjoint_wordCylinder_iff]
  rintro (h | h) <;> simp at h

/-- Every ternary Cantor word cylinder `cantorWordCylinder w` splits as the union of its `false`
and `true` one-bit extensions. -/
theorem cantorWordCylinder_append_false_union_true (w : List Bool) :
    cantorWordCylinder (w ++ [false]) ∪ cantorWordCylinder (w ++ [true]) =
      cantorWordCylinder w := by
  have hiunion : (⋃ b : Bool, PiNat.wordCylinder (w ++ [b])) = PiNat.wordCylinder w :=
    PiNat.iUnion_wordCylinder_append_singleton w
  have hbool : PiNat.wordCylinder (w ++ [false]) ∪ PiNat.wordCylinder (w ++ [true]) =
      ⋃ b : Bool, PiNat.wordCylinder (w ++ [b]) := by ext x; simp [Bool.exists_bool]
  rw [cantorWordCylinder_def, cantorWordCylinder_def, cantorWordCylinder_def,
    ← preimage_union, hbool, hiunion]

/-- The left endpoint $a_w = h_{\mathcal{C}}^{-1}(w \frown 0^\infty)$ of `cantorWordCylinder w`. -/
noncomputable def cantorWordLeftEndpoint (w : List Bool) : cantorSet :=
  cantorSetHomeomorphNatToBool.symm (PiNat.prependWord w fun _ ↦ false)

/-- Definitional expansion of `cantorWordLeftEndpoint`. -/
theorem cantorWordLeftEndpoint_def (w : List Bool) :
    cantorWordLeftEndpoint w =
      cantorSetHomeomorphNatToBool.symm (PiNat.prependWord w fun _ ↦ false) := rfl

/-- The right endpoint $b_w = h_{\mathcal{C}}^{-1}(w \frown 1^\infty)$ of `cantorWordCylinder w`. -/
noncomputable def cantorWordRightEndpoint (w : List Bool) : cantorSet :=
  cantorSetHomeomorphNatToBool.symm (PiNat.prependWord w fun _ ↦ true)

/-- Definitional expansion of `cantorWordRightEndpoint`. -/
theorem cantorWordRightEndpoint_def (w : List Bool) :
    cantorWordRightEndpoint w =
      cantorSetHomeomorphNatToBool.symm (PiNat.prependWord w fun _ ↦ true) := rfl

/-- Image of `cantorWordLeftEndpoint w` under `cantorSetHomeomorphNatToBool`. -/
@[simp, grind =]
theorem cantorSetHomeomorphNatToBool_cantorWordLeftEndpoint (w : List Bool) :
    cantorSetHomeomorphNatToBool (cantorWordLeftEndpoint w) =
      PiNat.prependWord w fun _ ↦ false := by simp [cantorWordLeftEndpoint]

/-- Image of `cantorWordRightEndpoint w` under `cantorSetHomeomorphNatToBool`. -/
@[simp, grind =]
theorem cantorSetHomeomorphNatToBool_cantorWordRightEndpoint (w : List Bool) :
    cantorSetHomeomorphNatToBool (cantorWordRightEndpoint w) =
      PiNat.prependWord w fun _ ↦ true := by simp [cantorWordRightEndpoint]

/-- The left endpoint `cantorWordLeftEndpoint w` belongs to `cantorWordCylinder w`. -/
theorem cantorWordLeftEndpoint_mem_cantorWordCylinder (w : List Bool) :
    cantorWordLeftEndpoint w ∈ cantorWordCylinder w := by simp

/-- The right endpoint `cantorWordRightEndpoint w` belongs to `cantorWordCylinder w`. -/
theorem cantorWordRightEndpoint_mem_cantorWordCylinder (w : List Bool) :
    cantorWordRightEndpoint w ∈ cantorWordCylinder w := by simp

private theorem coe_cantorSetHomeomorphNatToBool_symm_prependWord (w : List Bool) (y : ℕ → Bool) :
    (cantorSetHomeomorphNatToBool.symm (PiNat.prependWord w y) : ℝ) =
      (∑ i ∈ Finset.range w.length,
        Real.ofDigitsTerm (fun j ↦ cond (PiNat.prependWord w (fun _ ↦ false) j) (2 : Fin 3) 0) i) +
      ((3 : ℝ) ^ w.length)⁻¹ * Real.ofDigits (fun i ↦ cond (y i) (2 : Fin 3) 0) := by
  have hsymm : (cantorSetHomeomorphNatToBool.symm (PiNat.prependWord w y) : ℝ) =
      Real.ofDigits (fun i ↦ cond (PiNat.prependWord w y i) (2 : Fin 3) 0) := by
    change ((Continuous.homeoOfEquivCompactToT2 (f := cantorSetEquivNatToBool.symm) _ _) : ℝ) = _
    rfl
  rw [hsymm, Real.ofDigits_eq_sum_add_ofDigits _ w.length]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < w.length := Finset.mem_range.mp hi
    simp only [Real.ofDigitsTerm, PiNat.prependWord_apply_of_lt hi_lt]
  · congr 2
    ext i
    rw [Nat.add_comm, PiNat.prependWord_apply_length_add]

/-- The real span between `cantorWordRightEndpoint w` and `cantorWordLeftEndpoint w` equals
$((3 : \mathbb{R})^{|w|})^{-1}$. -/
theorem coe_cantorWordRightEndpoint_sub_leftEndpoint (w : List Bool) :
    (cantorWordRightEndpoint w : ℝ) - (cantorWordLeftEndpoint w : ℝ) =
      ((3 : ℝ) ^ w.length)⁻¹ := by
  rw [cantorWordRightEndpoint, cantorWordLeftEndpoint,
    coe_cantorSetHomeomorphNatToBool_symm_prependWord,
    coe_cantorSetHomeomorphNatToBool_symm_prependWord]
  have h0 : Real.ofDigits (fun _ : ℕ ↦ (0 : Fin 3)) = 0 := by
    simp [Real.ofDigits, Real.ofDigitsTerm]
  have h1 : Real.ofDigits (fun _ : ℕ ↦ (2 : Fin 3)) = 1 := Real.ofDigits_const_last_eq_one 2
  simp [h0, h1]

/-- Integer-power form $b_w - a_w = 3^{-|w|}$ of the ternary Cantor word-cylinder span. -/
theorem coe_cantorWordRightEndpoint_sub_leftEndpoint_zpow (w : List Bool) :
    (cantorWordRightEndpoint w : ℝ) - (cantorWordLeftEndpoint w : ℝ) =
      (3 : ℝ) ^ (-(w.length : ℤ)) := by
  rw [coe_cantorWordRightEndpoint_sub_leftEndpoint, zpow_neg, zpow_natCast]

/-- Every point `t` in `cantorWordCylinder w` lies between `cantorWordLeftEndpoint w` and
`cantorWordRightEndpoint w` in `ℝ`. -/
theorem coe_mem_Icc_endpoints_of_mem_cantorWordCylinder {w : List Bool} {t : cantorSet}
    (ht : t ∈ cantorWordCylinder w) :
    (cantorWordLeftEndpoint w : ℝ) ≤ (t : ℝ) ∧
      (t : ℝ) ≤ (cantorWordRightEndpoint w : ℝ) := by
  obtain ⟨y, hy⟩ := (PiNat.range_prependWord w ▸ ht :
    cantorSetHomeomorphNatToBool t ∈ range (PiNat.prependWord w))
  have ht_eq : t = cantorSetHomeomorphNatToBool.symm (PiNat.prependWord w y) := by
    rw [hy, cantorSetHomeomorphNatToBool.symm_apply_apply]
  rw [ht_eq, cantorWordLeftEndpoint, cantorWordRightEndpoint,
    coe_cantorSetHomeomorphNatToBool_symm_prependWord,
    coe_cantorSetHomeomorphNatToBool_symm_prependWord,
    coe_cantorSetHomeomorphNatToBool_symm_prependWord]
  have h0 : Real.ofDigits (fun _ : ℕ ↦ (0 : Fin 3)) = 0 := by
    simp [Real.ofDigits, Real.ofDigitsTerm]
  have h1 : Real.ofDigits (fun _ : ℕ ↦ (2 : Fin 3)) = 1 := Real.ofDigits_const_last_eq_one 2
  have hnonneg := Real.ofDigits_nonneg (fun i ↦ cond (y i) (2 : Fin 3) 0)
  have hle_one := Real.ofDigits_le_one (fun i ↦ cond (y i) (2 : Fin 3) 0)
  have hpow_nonneg : 0 ≤ ((3 : ℝ) ^ w.length)⁻¹ := by positivity
  simp only [Bool.cond_false, Bool.cond_true, h0, h1, mul_zero, add_zero, mul_one,
    le_add_iff_nonneg_right, add_le_add_iff_left]
  exact ⟨mul_nonneg hpow_nonneg hnonneg, mul_le_of_le_one_right hpow_nonneg hle_one⟩

end TernaryCantor
