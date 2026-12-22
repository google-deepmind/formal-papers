module

public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.RingTheory.NonUnitalSubring.Basic

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Order.Zorn
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import PaperLib.RingTheory.NonUnitalSubring.ZeroProductSequence

/-!
# Laffey's Theorem on Commutative Subrings of Infinite Rings

Formalization of T. J. Laffey's theorem (*On Commutative Subrings of Infinite Rings*,
Bull. London Math. Soc. 4 (1972), 3--5) under standard Lean axioms: every infinite associative
(non-unital or unital) ring $R$ contains an infinite multiplicatively commutative subring.

## Main declarations

- `NonUnitalRing.exists_infinite_isMulCommutative_nonUnitalSubring`: non-unital Laffey theorem.
- `Ring.exists_infinite_isMulCommutative_subring`: unital Laffey theorem.

## References

* Ivan-Vanja Boroja, Damjana Kokol Bukovšek, Nik Stopar, *When does an infinite ring have a
  finite compressed commuting graph?*, arXiv:2411.07358 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

section Laffey

universe u

/-! ### 1. Pigeonhole, Subring Filter, and Positive-Exponent Power Helpers -/

private def subringFilter {R : Type u} [NonUnitalNonAssocRing R]
    (S : NonUnitalSubring R) (P : R → Prop) (h0 : P 0)
    (hadd : ∀ {x y}, P x → P y → P (x + y)) (hneg : ∀ {x}, P x → P (-x))
    (hmul : ∀ {x y}, x ∈ S → y ∈ S → P x → P y → P (x * y)) : NonUnitalSubring R where
  carrier := {x ∈ S | P x}
  zero_mem' := ⟨zero_mem S, h0⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, hadd hx.2 hy.2⟩
  neg_mem' hx := ⟨neg_mem hx.1, hneg hx.2⟩
  mul_mem' hx hy := ⟨mul_mem hx.1 hy.1, hmul hx.1 hy.1 hx.2 hy.2⟩

private theorem exists_infinite_fiber {α β : Type*} [Infinite α] [Finite β] (f : α → β) :
    ∃ y : β, Infinite {x : α // f x = y} := by
  classical
  by_contra hnot; push Not at hnot
  have huniv : (Set.univ : Set α) = ⋃ y : β, {x : α | f x = y} := by ext x; simp
  exact Set.infinite_univ (huniv ▸ Set.finite_iUnion hnot)

private theorem exists_infinite_diff_fiber {α β : Type*} [Infinite α] [Finite β] (f : α → β) :
    ∃ x₀ : α, Infinite {x : α // f x = f x₀} := by
  obtain ⟨y, hy⟩ := exists_infinite_fiber f
  obtain ⟨x₀⟩ := (Infinite.nonempty _ : Nonempty {x : α // f x = y})
  exact ⟨x₀.val, by rw [x₀.property]; exact hy⟩

private def powSucc {R : Type u} [Mul R] : ℕ → R → R
  | 0, x => x
  | n + 1, x => powSucc n x * x

@[simp] private theorem powSucc_zero {R : Type u} [Mul R] (x : R) : powSucc 0 x = x := rfl

@[simp] private theorem powSucc_succ {R : Type u} [Mul R] (n : ℕ) (x : R) :
    powSucc (n + 1) x = powSucc n x * x := rfl

private theorem powSucc_add {R : Type u} [Semigroup R] (m n : ℕ) (x : R) :
    powSucc (m + n + 1) x = powSucc m x * powSucc n x := by
  induction n with
  | zero => simp
  | succ n ih => rw [show m + (n + 1) + 1 = (m + n + 1) + 1 by omega, powSucc_succ, ih,
      powSucc_succ, mul_assoc]

private theorem powSucc_mem {R : Type u} [NonUnitalNonAssocRing R] {S : NonUnitalSubring R}
    {x : R} (hx : x ∈ S) (n : ℕ) : powSucc n x ∈ S := by
  induction n with | zero => exact hx | succ n ih => exact mul_mem ih hx

private theorem powSucc_commute_self {R : Type u} [Semigroup R] (x : R) (n : ℕ) :
    Commute x (powSucc n x) := by
  induction n with
  | zero => exact Commute.refl x
  | succ n ih => exact ih.mul_right (Commute.refl x)

private theorem powSucc_sub_mul_idempotent {R : Type u} [NonUnitalRing R] {c e : R}
    (hce : Commute c e) (he : e * e = e) (n : ℕ) :
    powSucc n (c - c * e) = powSucc n c - powSucc n c * e := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [powSucc_succ, ih, powSucc_succ, sub_mul, mul_sub, mul_sub]
    have h1 : powSucc n c * (c * e) = (powSucc n c * c) * e := (mul_assoc _ _ _).symm
    have h2 : (powSucc n c * e) * c = (powSucc n c * c) * e := by
      calc (powSucc n c * e) * c = powSucc n c * (e * c) := mul_assoc _ _ _
        _ = powSucc n c * (c * e) := by rw [hce.eq]
        _ = (powSucc n c * c) * e := (mul_assoc _ _ _).symm
    have h3 : (powSucc n c * e) * (c * e) = (powSucc n c * c) * e := by
      rw [← mul_assoc (powSucc n c * e) c e, h2, mul_assoc, he]
    rw [h1, h2, h3]; abel

private theorem powSucc_eq_zero_of_le {R : Type u} [NonUnitalRing R] {z : R}
    {N : ℕ} (hN : powSucc N z = 0) : ∀ k : ℕ, N ≤ k → powSucc k z = 0 := by
  intro k hk; obtain ⟨d, rfl⟩ : ∃ d, k = N + d := ⟨k - N, by omega⟩; clear hk
  induction d with
  | zero => exact hN
  | succ d ih => rw [show N + (d + 1) = (N + d) + 1 by omega, powSucc_succ, ih, zero_mul]

private theorem exists_idempotent_of_finite {R : Type u} [NonUnitalRing R]
    {C : NonUnitalSubring R} [Finite C] {c : R} (hc : c ∈ C) :
    ∃ N : ℕ, ∃ e ∈ C, e * e = e ∧ powSucc N c = e := by
  have hnotinj : ¬ Function.Injective (fun n : ℕ ↦ (⟨powSucc n c, powSucc_mem hc n⟩ : C)) :=
    not_injective_infinite_finite _
  rw [Function.Injective] at hnotinj; push Not at hnotinj
  obtain ⟨r, s, hrs_eq, hrs_ne⟩ := hnotinj
  revert hrs_eq hrs_ne
  wlog hlt : r < s generalizing r s
  · intro hrs_eq hrs_ne
    exact this s r (lt_of_le_of_ne (not_lt.mp hlt) hrs_ne.symm) hrs_eq.symm hrs_ne.symm
  intro hrs_eq _
  have hval : powSucc r c = powSucc s c := congrArg Subtype.val hrs_eq
  obtain ⟨d, rfl⟩ : ∃ d, s = r + d + 1 := ⟨s - r - 1, by omega⟩
  have hstep : ∀ k : ℕ, r ≤ k → powSucc (k + d + 1) c = powSucc k c := by
    intro k hk; obtain ⟨t, rfl⟩ : ∃ t, k = r + t := ⟨k - r, by omega⟩
    cases t with
    | zero => simpa using hval.symm
    | succ t =>
      have h1 : r + (t + 1) + d + 1 = t + (r + d + 1) + 1 := by omega
      have h2 : r + (t + 1) = t + r + 1 := by omega
      rw [h1, powSucc_add, ← hval, ← powSucc_add, h2]
  have hmult : ∀ m k : ℕ, r ≤ k → powSucc (k + m * (d + 1)) c = powSucc k c := by
    intro m; induction m with
    | zero => intro k _; simp
    | succ m ih =>
      intro k hk; have h1 : k + (m + 1) * (d + 1) = (k + m * (d + 1)) + d + 1 := by ring
      rw [h1, hstep _ (by omega), ih k hk]
  have hge_r : r + 1 ≤ (r + 1) * (d + 1) := Nat.le_mul_of_pos_right (r + 1) (Nat.succ_pos d)
  let N : ℕ := (r + 1) * (d + 1) - 1
  refine ⟨N, powSucc N c, powSucc_mem hc N, ?_, rfl⟩
  have h2N : N + N + 1 = N + (r + 1) * (d + 1) := by omega
  rw [← powSucc_add, h2N, hmult (r + 1) N (by omega)]

/-! ### 2. Maximal Commutative Non-Unital Subring via Zorn's Lemma -/

private def chainSup {R : Type u} [NonUnitalNonAssocRing R]
    (c : Set (NonUnitalSubring R)) (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) :
    NonUnitalSubring R where
  carrier := ⋃ A ∈ c, (A : Set R)
  zero_mem' := by obtain ⟨A, hA⟩ := hne; exact Set.mem_biUnion hA (zero_mem A)
  add_mem' {x y} hx hy := by
    rw [Set.mem_iUnion₂] at hx hy ⊢; obtain ⟨A₁, hA₁, hx₁⟩ := hx; obtain ⟨A₂, hA₂, hy₂⟩ := hy
    rcases hc.total hA₁ hA₂ with h12 | h21
    · exact ⟨A₂, hA₂, add_mem (h12 hx₁) hy₂⟩
    · exact ⟨A₁, hA₁, add_mem hx₁ (h21 hy₂)⟩
  neg_mem' {x} hx := by
    rw [Set.mem_iUnion₂] at hx ⊢; obtain ⟨A, hA, hxA⟩ := hx; exact ⟨A, hA, neg_mem hxA⟩
  mul_mem' {x y} hx hy := by
    rw [Set.mem_iUnion₂] at hx hy ⊢; obtain ⟨A₁, hA₁, hx₁⟩ := hx; obtain ⟨A₂, hA₂, hy₂⟩ := hy
    rcases hc.total hA₁ hA₂ with h12 | h21
    · exact ⟨A₂, hA₂, mul_mem (h12 hx₁) hy₂⟩
    · exact ⟨A₁, hA₁, mul_mem hx₁ (h21 hy₂)⟩

private theorem exists_maximal_isMulCommutative {R : Type u} [NonUnitalRing R] :
    ∃ C : NonUnitalSubring R, IsMulCommutative C ∧
      ∀ D : NonUnitalSubring R, IsMulCommutative D → C ≤ D → D = C := by
  let commSet : Set (NonUnitalSubring R) := {C | IsMulCommutative C}
  have hbot : (⊥ : NonUnitalSubring R) ∈ commSet := ⟨⟨fun a b ↦ by
    ext; simp [NonUnitalSubring.mem_bot.mp a.property, NonUnitalSubring.mem_bot.mp b.property]⟩⟩
  obtain ⟨C, _, hCcomm, hCmax⟩ := zorn_le_nonempty₀ commSet (fun c hcSub hchain y hyc ↦ by
    refine ⟨chainSup c hchain ⟨y, hyc⟩, ⟨⟨fun a b ↦ ?_⟩⟩, fun z hzc x hx ↦ Set.mem_biUnion hzc hx⟩
    ext; have ha : (a : R) ∈ ⋃ A ∈ c, (A : Set R) := a.property
    have hb : (b : R) ∈ ⋃ A ∈ c, (A : Set R) := b.property
    rw [Set.mem_iUnion₂] at ha hb; obtain ⟨A₁, hA₁, ha₁⟩ := ha; obtain ⟨A₂, hA₂, hb₂⟩ := hb
    rcases hchain.total hA₁ hA₂ with h12 | h21
    · exact congrArg (Subtype.val : A₂ → R) ((hcSub hA₂).is_comm.comm ⟨a.val, h12 ha₁⟩ ⟨b.val, hb₂⟩)
    · exact congrArg (Subtype.val : A₁ →
        R) ((hcSub hA₁).is_comm.comm ⟨a.val, ha₁⟩ ⟨b.val, h21 hb₂⟩))
    ⊥ hbot
  exact ⟨C, hCcomm, fun D hD hCD ↦ le_antisymm (hCmax hD hCD) hCD⟩

private theorem false_of_infinite_finite_mul_range {R : Type u} [NonUnitalRing R]
    (hNoInf : ∀ S : NonUnitalSubring R, IsMulCommutative S → Finite S)
    {K : Set R} (hKinf : Infinite K)
    (hfin : Finite (Set.range (fun p : K × K ↦
        (p.1.val * p.2.val, p.2.val * p.1.val)))) : False := by
  classical
  let F := Set.range (fun p : K × K ↦ (p.1.val * p.2.val, p.2.val * p.1.val))
  have : Fintype F := Fintype.ofFinite F
  let u : ℕ → R := fun n ↦ (Infinite.natEmbedding K n).val
  obtain ⟨S, hSinf, hScomm⟩ :=
    NonUnitalRing.exists_infinite_isMulCommutative_of_injective_pair_mul_finite
      (fun _ _ h ↦ (Infinite.natEmbedding K).injective (Subtype.ext h))
      (T := Finset.univ.image (fun x : F ↦ x.val.1)) fun i j _ ↦
      Finset.mem_image.mpr ⟨⟨(u i * u j, u j * u i),
        ⟨(Infinite.natEmbedding K i, Infinite.natEmbedding K j), rfl⟩⟩, Finset.mem_univ _, rfl⟩
  exact Set.infinite_coe_iff.mp hSinf (Set.finite_coe_iff.mpr (hNoInf S hScomm))

/-! ### 4. Centralizer Index Reductions and Idempotents -/

private def centralizerSubring (R : Type u) [NonUnitalRing R] (a : R) : NonUnitalSubring R :=
  NonUnitalSubring.centralizer {a}

private theorem mem_centralizerSubring_iff {R : Type u} [NonUnitalRing R] {a x : R} :
    x ∈ centralizerSubring R a ↔ a * x = x * a := by
  simp [centralizerSubring, NonUnitalSubring.mem_centralizer_iff]

private def adRange {R : Type u} [NonUnitalRing R] (S : NonUnitalSubring R) (a : R) : Set R :=
  Set.range (fun x : S ↦ a * x.val - x.val * a)

private theorem adRange_mono {R : Type u} [NonUnitalRing R] {S T : NonUnitalSubring R}
    (hST : S ≤ T) (a : R) : adRange S a ⊆ adRange T a := by
  rintro _ ⟨x, rfl⟩; exact ⟨⟨x.val, hST x.property⟩, rfl⟩

private theorem finite_adRange_zero {R : Type u} [NonUnitalRing R] (S : NonUnitalSubring R) :
    (adRange S 0).Finite := by
  refine (Set.finite_singleton (0 : R)).subset ?_; rintro _ ⟨x, rfl⟩; simp

private theorem finite_adRange_add {R : Type u} [NonUnitalRing R] {S : NonUnitalSubring R}
    {a b : R} (ha : (adRange S a).Finite) (hb : (adRange S b).Finite) :
    (adRange S (a + b)).Finite := by
  have : Fintype (adRange S a) := ha.fintype; have : Fintype (adRange S b) := hb.fintype
  refine (Set.finite_range (fun p : adRange S a × adRange S b ↦ p.1.val + p.2.val)).subset ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨(⟨a * x.val - x.val * a, ⟨x, rfl⟩⟩, ⟨b * x.val - x.val * b, ⟨x, rfl⟩⟩), ?_⟩
  dsimp only; rw [add_mul, mul_add]; abel

private theorem finite_adRange_neg {R : Type u} [NonUnitalRing R] {S : NonUnitalSubring R}
    {a : R} (ha : (adRange S a).Finite) : (adRange S (-a)).Finite := by
  have : Fintype (adRange S a) := ha.fintype
  refine (Set.finite_range (fun p : adRange S a ↦ -p.val)).subset ?_
  rintro _ ⟨x, rfl⟩; refine ⟨⟨a * x.val - x.val * a, ⟨x, rfl⟩⟩, ?_⟩
  dsimp only; rw [neg_mul, mul_neg]; abel

private theorem finite_adRange_mul {R : Type u} [NonUnitalRing R] {S : NonUnitalSubring R}
    {a b : R} (ha : (adRange S a).Finite) (hb : (adRange S b).Finite) :
    (adRange S (a * b)).Finite := by
  have : Fintype (adRange S a) := ha.fintype; have : Fintype (adRange S b) := hb.fintype
  refine (Set.finite_range (fun p : adRange S a × adRange S b ↦ a * p.2.val +
      p.1.val * b)).subset ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨(⟨a * x.val - x.val * a, ⟨x, rfl⟩⟩, ⟨b * x.val - x.val * b, ⟨x, rfl⟩⟩), ?_⟩
  dsimp only; rw [mul_sub, sub_mul, mul_assoc, mul_assoc, mul_assoc]; abel

private theorem infinite_inf_centralizer {R : Type u} [NonUnitalRing R]
    {S : NonUnitalSubring R} (hS : (S : Set R).Infinite) {a : R} (ha : (adRange S a).Finite) :
    ((S ⊓ centralizerSubring R a : NonUnitalSubring R) : Set R).Infinite := by
  have : Infinite S := hS.to_subtype; have : Fintype (adRange S a) := ha.fintype
  obtain ⟨x₀, hx₀Inf⟩ :=
    exists_infinite_diff_fiber (fun x : S ↦ (⟨a * x.val - x.val * a, ⟨x, rfl⟩⟩ : adRange S a))
  let φ : {x : S // (⟨a * x.val - x.val * a, ⟨x, rfl⟩⟩ : adRange S a) =
      ⟨a * x₀.val - x₀.val * a, ⟨x₀, rfl⟩⟩} → R := fun x ↦ x.val.val - x₀.val
  refine (Set.infinite_range_of_injective (f := φ) fun x₁ x₂ h ↦
    Subtype.ext (Subtype.ext (sub_left_inj.mp h))).mono (Set.range_subset_iff.mpr fun x ↦ ?_)
  refine ⟨sub_mem x.val.property x₀.property, mem_centralizerSubring_iff.mpr ?_⟩
  have h1 : a * x.val.val - x.val.val * a = a * x₀.val - x₀.val * a :=
      congrArg Subtype.val x.property
  rw [mul_sub, sub_mul]
  have heq : (a * x.val.val - a * x₀.val) - (x.val.val * a - x₀.val * a) =
      (a * x.val.val - x.val.val * a) - (a * x₀.val - x₀.val * a) := by abel
  exact sub_eq_zero.mp (heq.trans (sub_eq_zero.mpr h1))

private theorem finite_adRange_of_inf_centralizer {R : Type u} [NonUnitalRing R]
    {S : NonUnitalSubring R} {e c : R} (he : (adRange S e).Finite)
    (hc : (adRange (S ⊓ centralizerSubring R e) c).Finite) : (adRange S c).Finite := by
  classical
  have : Fintype (adRange S e) := he.fintype
  have : Fintype (adRange (S ⊓ centralizerSubring R e) c) := hc.fintype
  let rep : adRange S e → S := fun y ↦ Classical.choose y.property
  have hrep : ∀ y : adRange S e, e * (rep y).val - (rep y).val * e = y.val :=
    fun y ↦ Classical.choose_spec y.property
  refine (Set.finite_range (fun p : adRange S e × adRange (S ⊓ centralizerSubring R e) c ↦
    (c * (rep p.1).val - (rep p.1).val * c) + p.2.val)).subset ?_
  rintro _ ⟨x, rfl⟩
  let y : adRange S e := ⟨e * x.val - x.val * e, ⟨x, rfl⟩⟩
  have hd_mem : x.val - (rep y).val ∈ S ⊓ centralizerSubring R e := by
    refine ⟨sub_mem x.property (rep y).property, mem_centralizerSubring_iff.mpr ?_⟩
    rw [mul_sub, sub_mul]
    have heq : (e * x.val - e * (rep y).val) - (x.val * e - (rep y).val * e) =
        (e * x.val - x.val * e) - (e * (rep y).val - (rep y).val * e) := by abel
    exact sub_eq_zero.mp (heq.trans (by rw [hrep y, sub_self]))
  let d : (S ⊓ centralizerSubring R e : NonUnitalSubring R) := ⟨x.val - (rep y).val, hd_mem⟩
  refine ⟨(y, ⟨c * d.val - d.val * c, ⟨d, rfl⟩⟩), ?_⟩; dsimp only [d]; rw [mul_sub, sub_mul]; abel

private theorem finite_adRange_of_idempotent {R : Type u} [NonUnitalRing R]
    (hNoInf : ∀ S : NonUnitalSubring R, IsMulCommutative S → Finite S)
    (S : NonUnitalSubring R) {e : R} (he : e * e = e) : (adRange S e).Finite := by
  let L : NonUnitalSubring R := NonUnitalSubring.closure {u : R | ∃ x ∈ S, u = e * x - e * x * e}
  have hLcomm : IsMulCommutative L := by
    refine NonUnitalSubring.isMulCommutative_closure ?_
    rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ _
    have hzero : ∀ a b : R, (e * a - e * a * e) * (e * b - e * b * e) = 0 := fun a b ↦ by
      have h1 : (e * a) * (e * b * e) = (e * a) * (e * b) * e := by simp only [mul_assoc]
      have h2 : (e * a * e) * (e * b) = (e * a) * (e * b) := by
        calc (e * a * e) * (e * b) = e * a * ((e * e) * b) := by simp only [mul_assoc]
          _ = (e * a) * (e * b) := by rw [he]
      have h3 : (e * a * e) * (e * b * e) = (e * a) * (e * b) * e := by
        calc (e * a * e) * (e * b * e) = e * a * ((e * e) * (b * e)) := by simp only [mul_assoc]
          _ = (e * a) * (e * b) * e := by rw [he]; simp only [mul_assoc]
      rw [sub_mul, mul_sub, mul_sub, h1, h2, h3]; abel
    simp [Commute, SemiconjBy, hzero x y, hzero y x]
  let M : NonUnitalSubring R := NonUnitalSubring.closure {u : R | ∃ x ∈ S, u = x * e - e * x * e}
  have hMcomm : IsMulCommutative M := by
    refine NonUnitalSubring.isMulCommutative_closure ?_
    rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ _
    have hzero : ∀ a b : R, (a * e - e * a * e) * (b * e - e * b * e) = 0 := fun a b ↦ by
      have h1 : (a * e) * (e * b * e) = (a * e) * (b * e) := by
        calc (a * e) * (e * b * e) = a * ((e * e) * (b * e)) := by simp only [mul_assoc]
          _ = (a * e) * (b * e) := by rw [he]; simp only [mul_assoc]
      have h2 : (e * a * e) * (e * b * e) = (e * a * e) * (b * e) := by
        calc (e * a * e) * (e * b * e) = (e * a) * ((e * e) * (b * e)) := by simp only [mul_assoc]
          _ = (e * a * e) * (b * e) := by rw [he]; simp only [mul_assoc]
      rw [sub_mul, mul_sub, mul_sub, h1, h2]; abel
    simp [Commute, SemiconjBy, hzero x y, hzero y x]
  have : Finite L := hNoInf L hLcomm; have : Finite M := hNoInf M hMcomm
  have : Fintype L := Fintype.ofFinite L; have : Fintype M := Fintype.ofFinite M
  refine (Set.finite_range (fun p : L × M ↦ p.1.val - p.2.val)).subset ?_
  rintro _ ⟨x, rfl⟩
  let uL : L := ⟨e * x.val -
      e * x.val * e, NonUnitalSubring.subset_closure ⟨x.val, x.property, rfl⟩⟩
  let uM : M := ⟨x.val * e -
      e * x.val * e, NonUnitalSubring.subset_closure ⟨x.val, x.property, rfl⟩⟩
  refine ⟨(uL, uM), ?_⟩; dsimp only [uL, uM]; abel

private theorem infinite_inf_centralizer_of_sq_central {R : Type u} [NonUnitalRing R]
    (hNoInf : ∀ S : NonUnitalSubring R, IsMulCommutative S → Finite S)
    {S : NonUnitalSubring R} {b : R} (hb_mem : b ∈ S)
    (hb2 : (adRange S (b * b)).Finite) (hb : (adRange S b).Infinite) :
    ((S ⊓ centralizerSubring R b : NonUnitalSubring R) : Set R).Infinite := by
  by_contra hfin
  have hfinSet : ((S ⊓ centralizerSubring R b : NonUnitalSubring R) : Set R).Finite :=
    Set.not_infinite.mp hfin
  let S₂ : NonUnitalSubring R := S ⊓ centralizerSubring R (b * b)
  have hb_S₂_inf : (adRange S₂ b).Infinite :=
    fun hfin2 ↦ hb (finite_adRange_of_inf_centralizer hb2 hfin2)
  have hanti : ∀ u ∈ adRange S₂ b, b * u = -u * b := by
    rintro _ ⟨x, rfl⟩
    calc b * (b * x.val - x.val * b) = (b * b) * x.val - b * x.val * b := by
          rw [mul_sub, mul_assoc b b x.val, ← mul_assoc b x.val b]
      _ = x.val * (b * b) - b * x.val * b := by rw [mem_centralizerSubring_iff.mp x.property.2]
      _ = -(b * x.val - x.val * b) * b := by rw [neg_mul, sub_mul, mul_assoc x.val b b]; abel
  have hprod_mem : ∀ u ∈ adRange S₂ b, ∀ v ∈ adRange S₂ b,
      u * v ∈ ((S ⊓ centralizerSubring R b : NonUnitalSubring R) : Set R) := by
    rintro _ ⟨xu, rfl⟩ _ ⟨xv, rfl⟩
    refine ⟨mul_mem (sub_mem (mul_mem hb_mem xu.property.1) (mul_mem xu.property.1 hb_mem))
      (sub_mem (mul_mem hb_mem xv.property.1)
          (mul_mem xv.property.1 hb_mem)), mem_centralizerSubring_iff.mpr ?_⟩
    have hu := hanti _ ⟨xu, rfl⟩; have hv := hanti _ ⟨xv, rfl⟩
    calc b * ((b * xu.val - xu.val * b) * (b * xv.val - xv.val * b))
          = (b * (b * xu.val - xu.val * b)) * (b * xv.val - xv.val * b) := (mul_assoc _ _ _).symm
      _ = (-(b * xu.val - xu.val * b) * b) * (b * xv.val - xv.val * b) := by rw [hu]
      _ = -(b * xu.val - xu.val * b) * (b * (b * xv.val - xv.val * b)) := by
          simp only [neg_mul, mul_assoc]
      _ = -(b * xu.val - xu.val * b) * (-(b * xv.val - xv.val * b) * b) := by rw [hv]
      _ = ((b * xu.val - xu.val * b) * (b * xv.val - xv.val * b)) * b := by
          simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
  have : Fintype ((S ⊓ centralizerSubring R b : NonUnitalSubring R) : Set R) := hfinSet.fintype
  let K := ((S ⊓ centralizerSubring R b : NonUnitalSubring R) : Set R)
  let g : Set.range
      (fun p : adRange S₂ b × adRange S₂ b ↦ (p.1.val * p.2.val, p.2.val * p.1.val)) → K × K :=
    fun z ↦
      ⟨⟨z.val.1, by
          obtain ⟨p, hp⟩ := z.property
          rw [← hp]; exact hprod_mem p.1.val p.1.property p.2.val p.2.property⟩,
       ⟨z.val.2, by
          obtain ⟨p, hp⟩ := z.property
          rw [← hp]; exact hprod_mem p.2.val p.2.property p.1.val p.1.property⟩⟩
  exact false_of_infinite_finite_mul_range hNoInf hb_S₂_inf.to_subtype
    (Finite.of_injective g fun _ _ h ↦ Subtype.ext (Prod.ext
      (congrArg Subtype.val (congrArg Prod.fst h)) (congrArg Subtype.val (congrArg Prod.snd h))))

/-! ### 5. Finite Field Frobenius Eigenspaces and Local Reduction -/

private theorem infinite_centralizer_of_finite_field_bimodule
    {T₀ : Type u} [NonUnitalRing T₀]
    (hNoInf : ∀ U : NonUnitalSubring T₀, IsMulCommutative U → Finite U)
    (F₁ : NonUnitalSubring T₀) [CommRing F₁] [IsLocalRing F₁] [Finite F₁]
    (hF₁_add : ∀ u v : F₁, ((u + v : F₁) : T₀) = (u : T₀) + (v : T₀))
    (hF₁_mul : ∀ u v : F₁, ((u * v : F₁) : T₀) = (u : T₀) * (v : T₀))
    (e₁ : T₀) (he₁F₁ : e₁ ∈ F₁) (he₁_one : (⟨e₁, he₁F₁⟩ : F₁) = 1)
    (T₁ : NonUnitalSubring T₀) (he₁_id : ∀ x ∈ T₁, e₁ * x = x ∧ x * e₁ = x)
    (M K : NonUnitalSubring T₀) (hMT₁ : M ≤ T₁) [Finite K]
    (hM_inf : (M : Set T₀).Infinite)
    (p : ℕ) [Fact (Nat.Prime p)] (hp_char : ringChar (IsLocalRing.ResidueField F₁) = p)
    (hM_char : ∀ y ∈ M, p • y = 0)
    (hF₁_M : ∀ f ∈ F₁, ∀ y ∈ M, f * y ∈ M ∧ y * f ∈ M)
    (hMK : ∀ y ∈ M, ∀ z ∈ K, y * z ∈ K ∧ z * y ∈ K)
    (hm_MK : ∀ m ∈ IsLocalRing.maximalIdeal F₁, ∀ y ∈ M, m.val * y ∈ K ∧ y * m.val ∈ K)
    (hm_cent : ∀ m ∈ IsLocalRing.maximalIdeal F₁, ∀ x ∈ T₁, m.val * x = x * m.val) :
    ∃ Z_F : Set T₀, Z_F.Infinite ∧ Z_F ⊆ T₁ ∧ ∀ z ∈ Z_F, ∀ f ∈ F₁, f * z = z * f := by
  classical
  let 𝕜 := IsLocalRing.ResidueField F₁
  have : Finite 𝕜 := Quotient.finite _; have : Fintype 𝕜 := Fintype.ofFinite 𝕜
  have : CharP (IsLocalRing.ResidueField F₁) p := hp_char ▸ ringChar.charP _
  have : CharP 𝕜 p := ‹CharP (IsLocalRing.ResidueField F₁) p›
  let : Algebra (ZMod p) 𝕜 := ZMod.algebra _ _
  obtain ⟨d, _, hq⟩ := FiniteField.card 𝕜 p
  have h0_eq : (0 : F₁) = @OfNat.ofNat F₁ 0
      (@Zero.toOfNat0 F₁ NonAssocSemiring.toNonUnitalNonAssocSemiring.toMulZeroClass.toZero) := by
    have h1 : (0 : F₁) + ((0 : ℕ) : F₁) = ((0 : ℕ) : F₁) :=
      Subtype.ext (by rw [hF₁_add]; exact zero_add _)
    have h2 : ((0 : ℕ) : F₁) + ((0 : ℕ) : F₁) = ((0 : ℕ) : F₁) := by
      rw [← Nat.cast_add]
    exact (add_right_cancel (h1.trans h2.symm)).trans Nat.cast_zero
  let secF : 𝕜 → F₁ := fun c ↦
    if hc0 : c = 0 then 0
    else if hc1 : c = 1 then 1
    else Classical.choose (Ideal.Quotient.mk_surjective c)
  have hsec_res : ∀ c : 𝕜, IsLocalRing.residue F₁ (secF c) = c := fun c ↦ by
    dsimp only [secF]; split_ifs with hc0 hc1
    · subst hc0; rw [h0_eq]; exact RingHom.map_zero _
    · subst hc1; exact RingHom.map_one _
    · exact Classical.choose_spec (Ideal.Quotient.mk_surjective c)
  let sec : 𝕜 → T₀ := fun c ↦ (secF c).val
  have hsec0 : sec 0 = 0 := by simp [sec, secF]
  have hsec1 : sec 1 = e₁ := by simp [sec, secF, ← he₁_one]
  have hres_sub_map : ∀ u v : F₁,
      IsLocalRing.residue F₁ (u - v) = IsLocalRing.residue F₁ u - IsLocalRing.residue F₁ v :=
    fun u v ↦ eq_sub_of_add_eq (by
      rw [← RingHom.map_add,
        (Subtype.ext (by rw [hF₁_add]; exact sub_add_cancel u.val v.val) : (u - v) + v = u)])
  have hres_sub : ∀ u v : F₁, IsLocalRing.residue F₁ u = IsLocalRing.residue F₁ v →
      u - v ∈ IsLocalRing.maximalIdeal F₁ := fun u v huv ↦ by
    rw [← IsLocalRing.ker_residue, RingHom.mem_ker, hres_sub_map, huv, sub_self]
  have hsec_add : ∀ (a b : 𝕜) (y : T₀), y ∈ M →
      (sec (a + b) - sec a - sec b) * y ∈ K ∧ y * (sec (a + b) - sec a - sec b) ∈ K :=
    fun a b y hy ↦ by
      have hm : secF (a + b) - secF a - secF b ∈ IsLocalRing.maximalIdeal F₁ :=
        hres_sub _ _ (by rw [hres_sub_map, hsec_res, hsec_res, hsec_res, add_sub_cancel_left])
      exact hm_MK _ hm y hy
  have hsec_mul : ∀ (a b : 𝕜) (y : T₀), y ∈ M →
      (sec (a * b) - sec a * sec b) * y ∈ K ∧ y * (sec (a * b) - sec a * sec b) ∈ K :=
    fun a b y hy ↦ by
      have hm : secF (a * b) - secF a * secF b ∈ IsLocalRing.maximalIdeal F₁ :=
        hres_sub _ _ (by rw [RingHom.map_mul, hsec_res, hsec_res, hsec_res])
      have h1 := hm_MK _ hm y hy
      change (sec (a * b) - ((secF a * secF b : F₁) : T₀)) * y ∈ K ∧
        y * (sec (a * b) - ((secF a * secF b : F₁) : T₀)) ∈ K at h1
      rwa [hF₁_mul] at h1
  have hsec_nat : ∀ (n : ℕ) (y : T₀), y ∈ M →
      (sec (n : 𝕜) * y - n • y) ∈ K ∧ (y * sec (n : 𝕜) - n • y) ∈ K := fun n y hy ↦ by
    have hm : secF (n : 𝕜) - (n : F₁) ∈ IsLocalRing.maximalIdeal F₁ :=
      hres_sub _ _ (by rw [map_natCast, hsec_res])
    have hval : ((n : F₁) : T₀) = n • e₁ := by
      clear hm
      induction n with
      | zero => rw [Nat.cast_zero, ← h0_eq, zero_smul]; rfl
      | succ n ihn => rw [Nat.cast_succ, hF₁_add, ihn, succ_nsmul, ← he₁_one]
    have h1 := hm_MK _ hm y hy
    change ((secF (n : 𝕜) : T₀) - ((n : F₁) : T₀)) * y ∈ K ∧
      y * ((secF (n : 𝕜) : T₀) - ((n : F₁) : T₀)) ∈ K at h1
    rwa [sub_mul, mul_sub, hval, smul_mul_assoc, mul_smul_comm,
      (he₁_id y (hMT₁ hy)).1, (he₁_id y (hMT₁ hy)).2] at h1
  let W : Fin d → Set T₀ := fun j ↦ {y ∈ M | ∀ c : 𝕜, sec c * y - y * sec (c ^ (p ^ j.val)) ∈ K}
  have hW0_eq : W ⟨0, d.pos⟩ = {y ∈ M | ∀ c : 𝕜, sec c * y - y * sec c ∈ K} := by ext y; simp [W]
  by_contra hnoZF
  have hW0_fin : (W ⟨0, d.pos⟩).Finite := by
    by_contra hW0_inf
    have hW0_inf' : {y ∈ M | ∀ c : 𝕜, sec c * y - y * sec c ∈ K}.Infinite := hW0_eq ▸ hW0_inf
    have : Infinite {y ∈ M | ∀ c : 𝕜, sec c * y - y * sec c ∈ K} := hW0_inf'.to_subtype
    have : Fintype K := Fintype.ofFinite K
    let f_K : {y ∈ M | ∀ c : 𝕜, sec c * y - y * sec c ∈ K} → (𝕜 → K) :=
      fun y c ↦ ⟨sec c * y.val - y.val * sec c, y.property.2 c⟩
    obtain ⟨y₀, hy₀Inf⟩ := exists_infinite_diff_fiber f_K
    let φ : {y : {y ∈ M | ∀ c : 𝕜, sec c * y - y * sec c ∈ K} // f_K y = f_K y₀} → T₀ :=
      fun y ↦ y.val.val - y₀.val
    refine hnoZF ⟨Set.range φ, Set.infinite_range_of_injective (f := φ) fun x₁ x₂ h ↦
      Subtype.ext (Subtype.ext (sub_left_inj.mp h)), ?_, ?_⟩
    · rintro _ ⟨y, rfl⟩; exact sub_mem (hMT₁ y.val.property.1) (hMT₁ y₀.property.1)
    · rintro _ ⟨y, rfl⟩ f hfF₁
      let c := IsLocalRing.residue F₁ ⟨f, hfF₁⟩
      have hm : (⟨f, hfF₁⟩ : F₁) - secF c ∈ IsLocalRing.maximalIdeal F₁ :=
        hres_sub _ _ (by rw [hsec_res])
      have h1 : sec c * y.val.val - y.val.val * sec c = sec c * y₀.val - y₀.val * sec c :=
        congrArg Subtype.val (congrFun y.property c)
      have hsec_comm : sec c * (y.val.val - y₀.val) = (y.val.val - y₀.val) * sec c := by
        rw [mul_sub, sub_mul]
        have heq : (sec c * y.val.val - sec c * y₀.val) - (y.val.val * sec c - y₀.val * sec c) =
            (sec c * y.val.val - y.val.val * sec c) - (sec c * y₀.val - y₀.val * sec c) := by abel
        exact sub_eq_zero.mp (heq.trans (sub_eq_zero.mpr h1))
      have hm_comm := hm_cent _ hm _ (sub_mem (hMT₁ y.val.property.1) (hMT₁ y₀.property.1))
      have hf_eq : f = ((⟨f, hfF₁⟩ : F₁) - secF c).val + sec c := by simp [sec]
      rw [hf_eq, add_mul, mul_add, hm_comm, hsec_comm]
  let proj : Fin d → T₀ → T₀ :=
    fun j y ↦ - ∑ u : 𝕜ˣ, sec u⁻¹.val * y * sec (u.val ^ (p ^ j.val))
  have hproj_W : ∀ (j : Fin d) (y : T₀), y ∈ M → proj j y ∈ W j := fun j y hy ↦ by
    refine ⟨neg_mem (M.toAddSubgroup.sum_mem fun u _ ↦
      (hF₁_M _ (secF _).property _ (hF₁_M _ (secF _).property y hy).1).2), fun c ↦ ?_⟩
    by_cases hc0 : c = 0
    · subst hc0; rw [zero_pow (pow_ne_zero j.val (Fact.out : Nat.Prime p).ne_zero), hsec0,
        zero_mul, mul_zero, sub_self]; exact zero_mem K
    · let v : 𝕜ˣ := Units.mk0 c hc0
      change sec v.val * proj j y - proj j y * sec (v.val ^ (p ^ j.val)) ∈ K
      dsimp only [proj]; rw [mul_neg, neg_mul, neg_sub_neg, Finset.mul_sum, Finset.sum_mul]
      rw [← Fintype.sum_equiv (Equiv.mulLeft v)
        (fun u ↦ sec v.val * (sec (v * u)⁻¹.val * y * sec ((v * u).val ^ (p ^ j.val))))
        (fun u ↦ sec v.val * (sec u⁻¹.val * y * sec (u.val ^ (p ^ j.val)))) (fun _ ↦ rfl),
        ← Finset.sum_sub_distrib]
      refine K.toAddSubgroup.sum_mem fun u _ ↦ ?_
      have hinv_u : v * (v * u)⁻¹ = u⁻¹ := by
        rw [mul_inv_rev, mul_comm u⁻¹ v⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
      have hinv : v.val * (v * u)⁻¹.val = u⁻¹.val := congrArg Units.val hinv_u
      have hpow : (v * u).val ^ (p ^ j.val) = u.val ^ (p ^ j.val) * v.val ^ (p ^ j.val) := by
        rw [Units.val_mul, mul_comm v.val u.val, mul_pow]
      let zR : T₀ := y * sec ((v * u).val ^ (p ^ j.val)); let zL : T₀ := sec u⁻¹.val * y
      have hL1 := (hsec_mul v.val (v * u)⁻¹.val zR (hF₁_M _ (secF _).property y hy).2).1
      rw [hinv, sub_mul, mul_assoc (sec v.val)] at hL1
      have hR1 := (hsec_mul (u.val ^ (p ^ j.val)) (v.val ^ (p ^ j.val)) zL (hF₁_M _
          (secF _).property y hy).1).2
      rw [← hpow, mul_sub, ← mul_assoc zL] at hR1
      have hdiff : (sec u⁻¹.val * y * sec (u.val ^ (p ^ j.val))) * sec (v.val ^ (p ^ j.val)) -
          sec v.val * (sec ((v * u)⁻¹.val) * y * sec ((v * u).val ^ (p ^ j.val))) =
          (sec u⁻¹.val * zR - sec v.val * (sec ((v * u)⁻¹.val) * zR)) -
          (zL * sec ((v * u).val ^ (p ^ j.val)) -
            (zL * sec (u.val ^ (p ^ j.val))) * sec (v.val ^ (p ^ j.val))) :=
        by dsimp only [zL, zR]; simp only [mul_assoc]; abel
      rw [hdiff]; exact sub_mem hL1 hR1
  let tr : 𝕜 →ₗ[ZMod p] 𝕜 :=
    { toFun := fun x ↦ ∑ j : Fin d, x ^ (p ^ j.val)
      map_add' := fun x y ↦ by simp only [add_pow_char_pow, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, Algebra.smul_def, mul_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
        induction j.val with
        | zero => simp
        | succ k ihk => rw [pow_succ, pow_mul, ihk, ← map_pow, ZMod.pow_card] }
  have htr_frob : ∀ x : 𝕜, (tr x) ^ p = tr x := fun x ↦ by
    obtain ⟨d', hd'⟩ : ∃ d', (d : ℕ) = d' + 1 := ⟨(d : ℕ) - 1, by have := d.pos; omega⟩
    have hpow_sum : (∑ j : Fin (d' + 1), x ^ (p ^ j.val)) ^ p =
        ∑ j : Fin (d' + 1), (x ^ (p ^ j.val)) ^ p := by
      induction (Finset.univ : Finset (Fin (d' + 1))) using Finset.induction_on with
      | empty => simp [zero_pow (Fact.out : Nat.Prime p).ne_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]
    have htr_d' : tr x = ∑ j : Fin (d' + 1), x ^ (p ^ j.val) :=
      Fintype.sum_equiv (finCongr hd') (fun j : Fin d ↦ x ^ (p ^ j.val))
        (fun j : Fin (d' + 1) ↦ x ^ (p ^ j.val)) (fun _ ↦ rfl)
    rw [htr_d', hpow_sum]
    simp_rw [fun j : Fin (d' + 1) ↦ show (x ^ (p ^ j.val)) ^ p = x ^ (p ^ (j.val + 1)) by
      rw [← pow_mul, ← pow_succ]]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp only [Fin.val_last, Fin.val_zero, Fin.val_castSucc, Fin.val_succ]
    have htop : x ^ (p ^ (d' + 1)) = x ^ (p ^ 0) := by
      rw [← hd', ← hq, FiniteField.pow_card x, pow_zero, pow_one]
    rw [htop, add_comm]
  have hex_tr : ∃ x₀ : 𝕜, tr x₀ ≠ 0 := by
    let P : Polynomial 𝕜 := ∑ j : Fin d, Polynomial.X ^ (p ^ j.val)
    have hP_coeff : P.coeff 1 = 1 := by
      change (Polynomial.lcoeff 𝕜 1) P = 1
      simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single ⟨0, d.pos⟩]
      · simp
      · intro j _ hj; have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)
        simp [(Nat.ne_of_gt
          (Nat.one_lt_pow (Nat.ne_of_gt hj_pos) (Fact.out : Nat.Prime p).one_lt)).symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hP_ne : P ≠ 0 := fun h ↦ by simp [h] at hP_coeff
    have hP_deg : P.natDegree < Fintype.card 𝕜 := by
      rw [hq]; refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      change Finset.univ.sup (fun j : Fin d ↦ (Polynomial.X ^
          (p ^ j.val) : Polynomial 𝕜).natDegree) <
        p ^ (d : ℕ)
      rw [Finset.sup_lt_iff (Nat.pos_of_ne_zero (pow_ne_zero d (Fact.out : Nat.Prime p).ne_zero))]
      intro j _; exact lt_of_le_of_lt (Polynomial.natDegree_X_pow_le _)
        (Nat.pow_lt_pow_right (Fact.out : Nat.Prime p).one_lt j.isLt)
    obtain ⟨x₀, hx₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt (Multiset.toFinset_card_le _)
        (lt_of_le_of_lt (Polynomial.card_roots' P) hP_deg))
    refine ⟨x₀, fun hzero ↦ hx₀.2 ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
    change Polynomial.evalRingHom x₀ P = 0
    simpa [P, tr, map_sum] using hzero
  have htr_prime : ∀ x : 𝕜, ∃ c : ZMod p, algebraMap (ZMod p) 𝕜 c = tr x := fun x ↦ by
    let Q : Polynomial 𝕜 := Polynomial.X ^ p - Polynomial.X
    have hp_gt1 : 1 < p := (Fact.out : Nat.Prime p).one_lt
    have hQ_ne : Q ≠ 0 := fun h ↦ by
      have hc : Q.coeff p = 1 := by
        simp [Q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Nat.ne_of_gt hp_gt1]
      simp [h] at hc
    have hQ_deg : Q.natDegree ≤ p := le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (Polynomial.natDegree_X_pow_le p)
        (le_trans Polynomial.natDegree_X_le (Nat.le_of_lt hp_gt1)))
    let Sp : Finset 𝕜 := Finset.univ.image (algebraMap (ZMod p) 𝕜)
    have hSp_sub : Sp ⊆ Q.roots.toFinset := fun z hz ↦ by
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
      simp [Q, ← map_pow, ZMod.pow_card]
    have hSp_card : Sp.card = p := by
      rw [Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ, ZMod.card]
    have heq_set : Sp = Q.roots.toFinset := Finset.eq_of_subset_of_card_le hSp_sub
      (hSp_card ▸ le_trans (Multiset.toFinset_card_le _)
        (le_trans (Polynomial.card_roots' Q) hQ_deg))
    have hmem_roots : tr x ∈ Q.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
      simp [Q, htr_frob x]
    rw [← heq_set] at hmem_roots; obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hmem_roots; exact ⟨c, hc⟩
  let trZ : 𝕜 →ₗ[ZMod p] ZMod p :=
    { toFun := fun x ↦ Classical.choose (htr_prime x)
      map_add' := fun x y ↦ (RingHom.injective (algebraMap (ZMod p) 𝕜)) (by
        rw [Classical.choose_spec (htr_prime (x + y)), map_add,
          map_add (algebraMap (ZMod p) 𝕜), Classical.choose_spec (htr_prime x),
          Classical.choose_spec (htr_prime y)])
      map_smul' := fun c x ↦ (RingHom.injective (algebraMap (ZMod p) 𝕜)) (by
        calc algebraMap (ZMod p) 𝕜 (Classical.choose (htr_prime (c • x)))
            = tr (c • x) := Classical.choose_spec (htr_prime (c • x))
          _ = algebraMap (ZMod p) 𝕜 c * tr x := by rw [tr.map_smul, Algebra.smul_def]
          _ = algebraMap (ZMod p) 𝕜 c * algebraMap (ZMod p) 𝕜 (Classical.choose (htr_prime x)) := by
              rw [Classical.choose_spec (htr_prime x)]
          _ = algebraMap (ZMod p) 𝕜 (c • Classical.choose (htr_prime x)) := by
              rw [← map_mul, smul_eq_mul]) }
  have htrZ_spec : ∀ x : 𝕜, algebraMap (ZMod p) 𝕜 (trZ x) = tr x :=
    fun x ↦ Classical.choose_spec (htr_prime x)
  obtain ⟨x₀, hx₀⟩ := hex_tr
  have htrZ_x₀ : trZ x₀ ≠ 0 := fun h ↦ hx₀ (by rw [← htrZ_spec x₀, h, map_zero])
  let B := Module.Free.chooseBasis (ZMod p) 𝕜; let ι := Module.Free.ChooseBasisIndex (ZMod p) 𝕜
  have : Fintype ι := Module.Free.ChooseBasisIndex.fintype (ZMod p) 𝕜
  let Φ : 𝕜 →ₗ[ZMod p] (𝕜 →ₗ[ZMod p] ZMod p) :=
    { toFun := fun a ↦
        { toFun := fun b ↦ trZ (a * b), map_add' := fun _ _ ↦ by rw [mul_add, map_add]
          map_smul' := fun _ _ ↦ by rw [mul_smul_comm, map_smul, RingHom.id_apply] }
      map_add' := fun _ _ ↦ by ext b; simp [add_mul, map_add]
      map_smul' := fun _ _ ↦ by ext b; simp [map_smul] }
  have hΦ_inj : Function.Injective Φ := fun a₁ a₂ ha ↦ by
    have hdiff : Φ (a₁ - a₂) = 0 := by rw [map_sub, ha, sub_self]
    by_contra hne
    have h0 := congrFun (congrArg DFunLike.coe hdiff) ((a₁ - a₂)⁻¹ * x₀)
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at h0
    rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hne), one_mul] at h0; exact htrZ_x₀ h0
  let dualEquiv : (ι → ZMod p) ≃ (𝕜 →ₗ[ZMod p] ZMod p) := (B.constr (ZMod p)).toEquiv
  have : Fintype (𝕜 →ₗ[ZMod p] ZMod p) := Fintype.ofEquiv (ι → ZMod p) dualEquiv
  have hΦ_surj : Function.Surjective Φ := ((Fintype.bijective_iff_injective_and_card Φ).mpr
    ⟨hΦ_inj, ((Fintype.card_congr dualEquiv).symm.trans
      ((Fintype.card_congr Finsupp.equivFunOnFinite.symm).trans
        (Fintype.card_congr B.repr.toEquiv.symm))).symm⟩).2
  let B' : ι → 𝕜 := fun i ↦ Classical.choose (hΦ_surj (B.coord i))
  have hB'_sum : ∀ x : 𝕜, ∑ i : ι, trZ (x * B' i) • B i = x := fun x ↦ by
    have hsp : ∀ i : ι, trZ (x * B' i) = B.coord i x := fun i ↦ by
      simpa [Φ, mul_comm] using
        congrFun (congrArg DFunLike.coe (Classical.choose_spec (hΦ_surj (B.coord i)))) x
    simp_rw [hsp]; exact B.sum_repr x
  have hrecon : ∀ y ∈ M,
      y - ∑ i : ι, ∑ j : Fin d, sec (B i) * proj j (y * sec ((B' i) ^ (p ^ j.val))) ∈ K := by
    intro y hy
    have hsec_add_R : ∀ (s : Finset (Fin d)) (f : Fin d → 𝕜) (z : T₀), z ∈ M →
        z * sec (∑ j ∈ s, f j) - ∑ j ∈ s, z * sec (f j) ∈ K := fun s f z hz ↦ by
      induction s using Finset.induction_on with
      | empty => simp [hsec0, zero_mem K]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have h1 := (hsec_add (f a) (∑ j ∈ s, f j) z hz).2; rw [mul_sub, mul_sub] at h1
        have heq : z * sec (f a + ∑ j ∈ s, f j) - (z * sec (f a) + ∑ j ∈ s, z * sec (f j)) =
            (z * sec (f a + ∑ j ∈ s, f j) - z * sec (f a) - z * sec (∑ j ∈ s, f j)) +
            (z * sec (∑ j ∈ s, f j) - ∑ j ∈ s, z * sec (f j)) := by abel
        rw [heq]; exact add_mem h1 ih
    have hsec_add_L : ∀ (s : Finset ι) (f : ι → 𝕜),
        sec (∑ i ∈ s, f i) * y - ∑ i ∈ s, sec (f i) * y ∈ K := fun s f ↦ by
      induction s using Finset.induction_on with
      | empty => simp [hsec0, zero_mem K]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have h1 := (hsec_add (f a) (∑ i ∈ s, f i) y hy).1; rw [sub_mul, sub_mul] at h1
        have heq : sec (f a + ∑ i ∈ s, f i) * y - (sec (f a) * y + ∑ i ∈ s, sec (f i) * y) =
            (sec (f a + ∑ i ∈ s, f i) * y - sec (f a) * y - sec (∑ i ∈ s, f i) * y) +
            (sec (∑ i ∈ s, f i) * y - ∑ i ∈ s, sec (f i) * y) := by abel
        rw [heq]; exact add_mem h1 ih
    let term_u (u : 𝕜ˣ) : T₀ := ∑ i : ι, ∑ j : Fin d,
      sec (B i) * (sec u⁻¹.val * (y * sec ((B' i) ^ (p ^ j.val))) * sec (u.val ^ (p ^ j.val)))
    have houter_u : ∀ u : 𝕜ˣ, term_u u - y ∈ K := fun u ↦ by
      let s_i (i : ι) : T₀ := (trZ (u.val * B' i)).val • (sec (B i * u⁻¹.val) * y)
      have hinner : ∀ i : ι, (∑ j : Fin d, sec (B i) * (sec u⁻¹.val *
          (y * sec ((B' i) ^ (p ^ j.val))) * sec (u.val ^ (p ^ j.val)))) - s_i i ∈ K := fun i ↦ by
        let z0 := sec (B i * u⁻¹.val) * y; have hz0 : z0 ∈ M := (hF₁_M _ (secF _).property y hy).1
        have hsum_j : (∑ j : Fin d, sec (B i) * (sec u⁻¹.val * (y * sec ((B' i) ^ (p ^ j.val))) *
            sec (u.val ^ (p ^ j.val)))) -
                ∑ j : Fin d, z0 * sec ((B' i * u.val) ^ (p ^ j.val)) ∈ K := by
          rw [← Finset.sum_sub_distrib]; refine K.toAddSubgroup.sum_mem fun j _ ↦ ?_
          let wL := y * sec ((B' i) ^ (p ^ j.val)) * sec (u.val ^ (p ^ j.val))
          have h1 :=
            (hsec_mul (B i) u⁻¹.val wL (hF₁_M _ (secF _).property _ (hF₁_M _
                (secF _).property y hy).2).2).1
          have h2 := (hsec_mul ((B' i) ^ (p ^ j.val)) (u.val ^ (p ^ j.val)) z0 hz0).2
          rw [← mul_pow] at h2
          have heq : sec (B i) * (sec u⁻¹.val * (y * sec ((B' i) ^ (p ^ j.val))) *
              sec (u.val ^ (p ^ j.val))) - z0 * sec ((B' i * u.val) ^ (p ^ j.val)) =
              -((sec (B i * u⁻¹.val) - sec (B i) * sec u⁻¹.val) * wL) -
              (z0 * (sec ((B' i * u.val) ^ (p ^ j.val)) -
                sec ((B' i) ^ (p ^ j.val)) * sec (u.val ^ (p ^ j.val)))) := by
            dsimp only [z0, wL]; simp only [sub_mul, mul_sub, mul_assoc]; abel
          rw [heq]; exact sub_mem (neg_mem h1) h2
        have htr_cast : (∑ j : Fin d, (B' i * u.val) ^ (p ^ j.val)) =
            ((trZ (u.val * B' i)).val : 𝕜) := by
          change tr (B' i * u.val) = _
          rw [mul_comm (B' i) u.val, ← htrZ_spec (u.val * B' i)]
          conv_lhs => rw [← ZMod.natCast_zmod_val (trZ (u.val * B' i)), map_natCast]
        have hcomb : (∑ j : Fin d, sec (B i) * (sec u⁻¹.val * (y * sec ((B' i) ^ (p ^ j.val))) *
            sec (u.val ^ (p ^ j.val)))) - s_i i =
            ((∑ j : Fin d, sec (B i) * (sec u⁻¹.val * (y * sec ((B' i) ^ (p ^ j.val))) *
              sec (u.val ^ (p ^ j.val)))) - ∑ j : Fin d, z0 * sec ((B' i * u.val) ^ (p ^ j.val))) -
            (z0 * sec (∑ j : Fin d, (B' i * u.val) ^ (p ^ j.val)) -
              ∑ j : Fin d, z0 * sec ((B' i * u.val) ^ (p ^ j.val))) +
            (z0 * sec (((trZ (u.val * B' i)).val : 𝕜)) - s_i i) := by
          dsimp only [s_i, z0]; rw [htr_cast]; abel
        rw [hcomb]
        exact add_mem (sub_mem hsum_j (hsec_add_R Finset.univ _ z0 hz0)) (hsec_nat _ z0 hz0).2
      have hsum_i : term_u u - ∑ i : ι, s_i i ∈ K := by
        dsimp only [term_u]; rw [← Finset.sum_sub_distrib]
        exact K.toAddSubgroup.sum_mem fun i _ ↦ hinner i
      have hsmul_step : ∀ i : ι, s_i i - sec ((trZ (u.val * B' i) • B i) * u⁻¹.val) * y ∈ K :=
        fun i ↦ by
          have h1 := (hsec_nat (trZ (u.val * B' i)).val (sec (B i * u⁻¹.val) * y)
            (hF₁_M _ (secF _).property y hy).1).1
          have h2 := (hsec_mul ((trZ (u.val * B' i)).val : 𝕜) (B i * u⁻¹.val) y hy).1
          have hsmul_eq : (trZ (u.val * B' i) • B i) * u⁻¹.val =
              ((trZ (u.val * B' i)).val : 𝕜) * (B i * u⁻¹.val) := by
            conv_lhs =>
              arg 1
              rw [← ZMod.natCast_zmod_val (trZ (u.val * B' i)), Algebra.smul_def, map_natCast]
            rw [mul_assoc]
          dsimp only [s_i]; rw [hsmul_eq]
          have heq : (trZ (u.val * B' i)).val • (sec (B i * u⁻¹.val) * y) -
              sec (((trZ (u.val * B' i)).val : 𝕜) * (B i * u⁻¹.val)) * y =
              -((sec (((trZ (u.val * B' i)).val : 𝕜) * (B i * u⁻¹.val)) -
                sec ((trZ (u.val * B' i)).val : 𝕜) * sec (B i * u⁻¹.val)) * y) -
              (sec ((trZ (u.val * B' i)).val : 𝕜) * (sec (B i * u⁻¹.val) * y) -
                (trZ (u.val * B' i)).val • (sec (B i * u⁻¹.val) * y)) := by
            rw [sub_mul, mul_assoc]; abel
          rw [heq]; exact sub_mem (neg_mem h2) h1
      have hlast : sec (∑ i : ι, (trZ (u.val * B' i) • B i) * u⁻¹.val) * y = y := by
        have hbasis_id : (∑ i : ι, (trZ (u.val * B' i) • B i) * u⁻¹.val) = 1 := by
          rw [← Finset.sum_mul, hB'_sum u.val, ← Units.val_mul, mul_inv_cancel, Units.val_one]
        rw [hbasis_id, hsec1, (he₁_id y (hMT₁ hy)).1]
      have hcomb2 : term_u u - y = (term_u u - ∑ i : ι, s_i i) +
          (∑ i : ι, (s_i i - sec ((trZ (u.val * B' i) • B i) * u⁻¹.val) * y)) -
          (sec (∑ i : ι, (trZ (u.val * B' i) • B i) * u⁻¹.val) * y -
            ∑ i : ι, sec ((trZ (u.val * B' i) • B i) * u⁻¹.val) * y) := by
        rw [Finset.sum_sub_distrib, hlast]; abel
      rw [hcomb2]
      exact sub_mem (add_mem hsum_i (K.toAddSubgroup.sum_mem fun i _ ↦ hsmul_step i))
        (hsec_add_L Finset.univ _)
    have hswap : (∑ i : ι, ∑ j : Fin d, sec (B i) * proj j (y * sec ((B' i) ^ (p ^ j.val)))) =
        - ∑ u : 𝕜ˣ, term_u u := by
      dsimp only [proj, term_u]; simp_rw [mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
      congr 1
      calc ∑ i : ι, ∑ j : Fin d, ∑ u : 𝕜ˣ,
            sec (B i) * (sec u⁻¹.val * (y * sec ((B' i) ^ (p ^ j.val))) * sec (u.val ^ (p ^ j.val)))
          = ∑ i : ι, ∑ u : 𝕜ˣ, ∑ j : Fin d,
            sec (B i) * (sec u⁻¹.val * (y * sec ((B' i) ^ (p ^ j.val))) * sec (u.val ^
                (p ^ j.val))) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ u : 𝕜ˣ, ∑ i : ι, ∑ j : Fin d,
            sec (B i) * (sec u⁻¹.val * (y * sec ((B' i) ^ (p ^ j.val))) * sec (u.val ^
                (p ^ j.val))) :=
          Finset.sum_comm
    have hsum_y : (∑ _ : 𝕜ˣ, y) + y = 0 := by
      rw [Finset.sum_const, Finset.card_univ, ← succ_nsmul, Fintype.card_units, hq,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero (pow_ne_zero d (Fact.out : Nat.Prime p).ne_zero))]
      obtain ⟨d', hd'⟩ : ∃ d', (d : ℕ) = d' + 1 := ⟨(d : ℕ) - 1, by have := d.pos; omega⟩
      rw [hd', pow_succ, mul_smul, hM_char y hy, smul_zero]
    have heq_y : y - ∑ i : ι, ∑ j : Fin d, sec (B i) * proj j (y * sec ((B' i) ^ (p ^ j.val))) =
        (∑ u : 𝕜ˣ, (term_u u - y)) + ((∑ _ : 𝕜ˣ, y) + y) := by
      rw [hswap, Finset.sum_sub_distrib]; abel
    rw [heq_y, hsum_y, add_zero]; exact K.toAddSubgroup.sum_mem fun u _ ↦ houter_u u
  have hex_Wj_inf : ∃ j : Fin d, (W j).Infinite := by
    by_contra hnot; push Not at hnot
    have : Fintype K := Fintype.ofFinite K
    let S_terms : Finset T₀ := (Finset.univ ×ˢ Finset.univ).biUnion fun q : ι × Fin d ↦
      (hnot q.2).toFinset.image (fun z ↦ sec (B q.1) * z)
    let S_all : Finset T₀ := (Finset.univ : Finset K).biUnion fun k ↦
      (Finset.univ : Finset (ι × Fin d → S_terms)).image fun g ↦ k.val + ∑ q, (g q).val
    exact hM_inf (S_all.finite_toSet.subset fun y hy ↦ by
      let k : K := ⟨y - ∑ i : ι, ∑ j : Fin d, sec (B i) * proj j (y * sec ((B' i) ^ (p ^ j.val))),
        hrecon y hy⟩
      let g : ι × Fin d → S_terms := fun q ↦
        ⟨sec (B q.1) * proj q.2 (y * sec ((B' q.1) ^ (p ^ q.2.val))),
          Finset.mem_biUnion.mpr ⟨q, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            Finset.mem_image.mpr ⟨proj q.2 (y * sec ((B' q.1) ^ (p ^ q.2.val))),
              (hnot q.2).mem_toFinset.mpr
                (hproj_W q.2 _ (hF₁_M _ (secF _).property y hy).2), rfl⟩⟩⟩
      refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
        Finset.mem_image.mpr ⟨g, Finset.mem_univ g, ?_⟩⟩)
      dsimp only [k, g]
      rw [Fintype.sum_prod_type]
      exact sub_add_cancel _ _)
  obtain ⟨j, hj_inf⟩ := hex_Wj_inf
  have hj_ne0 : j.val ≠ 0 :=
    fun h0 ↦ Set.not_infinite.mpr hW0_fin ((Fin.ext h0 : j = ⟨0, d.pos⟩) ▸ hj_inf)
  let g_gcd := Nat.gcd j.val d
  have hg_pos : 0 < g_gcd := Nat.pos_of_ne_zero fun h ↦ hj_ne0 (Nat.gcd_eq_zero_iff.mp h).1
  let m := (d : ℕ) / g_gcd
  have hm_ge2 : 2 ≤ m := by
    have hlt_d : (j.val).gcd d < (d : ℕ) :=
      lt_of_le_of_lt (Nat.gcd_le_left d (Nat.pos_of_ne_zero hj_ne0)) j.isLt
    obtain ⟨t, ht⟩ := Nat.gcd_dvd_right j.val d
    have ht_ge2 : 2 ≤ t := by
      by_contra hlt
      have : (j.val).gcd d * t ≤ (j.val).gcd d * 1 := Nat.mul_le_mul_left _ (by omega)
      omega
    exact (Nat.le_div_iff_mul_le hg_pos).mpr
      (by rw [mul_comm, ht]; exact Nat.mul_le_mul_left _ ht_ge2)
  let m' := m - 2
  have hd_dvd : (d : ℕ) ∣ j.val * m := by
    obtain ⟨a, ha⟩ := Nat.gcd_dvd_left j.val d; obtain ⟨b, hb⟩ := Nat.gcd_dvd_right j.val d
    have hm_eq : m = b := Nat.div_eq_of_eq_mul_left hg_pos (by linarith : (d : ℕ) = b * g_gcd)
    refine ⟨a, ?_⟩
    calc j.val * m = (g_gcd * a) * b := by rw [ha, hm_eq]
      _ = (g_gcd * b) * a := by ring
      _ = (d : ℕ) * a := by rw [← hb]
  have hpow_id : ∀ c : 𝕜, c ^ (p ^ (j.val * m)) = c := fun c ↦ by
    obtain ⟨t, ht⟩ := hd_dvd; rw [ht, pow_mul, ← hq]; clear ht
    induction t with
    | zero => simp
    | succ t iht => rw [pow_succ, pow_mul, iht, FiniteField.pow_card]
  have : Infinite (W j) := hj_inf.to_subtype
  have hw_inj : Function.Injective (fun n : ℕ ↦ (Infinite.natEmbedding (W j) n).val) :=
    fun _ _ h ↦ (Infinite.natEmbedding (W j)).injective (Subtype.ext h)
  have : Fintype (W ⟨0, d.pos⟩) := hW0_fin.fintype
  obtain ⟨S_res, hS_inf, hS_comm⟩ :=
    NonUnitalRing.exists_infinite_isMulCommutative_of_injective_tuple_mul_finite (m := m') hw_inj
      (T := (W ⟨0, d.pos⟩).toFinset) fun f hf _ ↦ by
        rw [Set.mem_toFinset]
        have hprod_ind : ∀ (r : ℕ) (g_tup : Fin (r + 1) → T₀), (∀ i, g_tup i ∈ W j) →
            NonUnitalSubring.tupleProd g_tup ∈ M ∧
              ∀ c : 𝕜, sec c * NonUnitalSubring.tupleProd g_tup -
                NonUnitalSubring.tupleProd g_tup * sec (c ^ ((p ^ j.val) ^ (r + 1))) ∈ K :=
          fun r ↦ by
            induction r with
            | zero =>
              intro g_tup hg; obtain ⟨h0M, h0K⟩ := hg 0
              exact ⟨h0M, by simpa using h0K⟩
            | succ r ihr =>
              intro g_tup hg
              obtain ⟨hyM, hyK⟩ := hg 0
              obtain ⟨hzM, hzK⟩ := ihr (fun i ↦ g_tup i.succ) (fun i ↦ hg i.succ)
              let y := g_tup 0
              let z := NonUnitalSubring.tupleProd (fun i : Fin (r + 1) ↦ g_tup i.succ)
              rw [NonUnitalSubring.tupleProd_succ]
              refine ⟨mul_mem hyM hzM, fun c ↦ ?_⟩
              have h1 := (hMK z hzM _ (hyK c)).2
              have h2 := (hMK y hyM _ (hzK (c ^ (p ^ j.val)))).1
              rw [← pow_mul, ← pow_succ'] at h2
              have heq : sec c * (y * z) - (y * z) * sec (c ^ ((p ^ j.val) ^ (r + 2))) =
                  (sec c * y - y * sec (c ^ (p ^ j.val))) * z +
                  y * (sec (c ^ (p ^ j.val)) * z - z * sec (c ^ ((p ^ j.val) ^ (r + 2)))) := by
                simp only [sub_mul, mul_sub, mul_assoc]; abel
              rw [heq]; exact add_mem h1 h2
        obtain ⟨hprodM, hprodK⟩ := hprod_ind (m' + 1) f fun i ↦ by
          obtain ⟨n, hn⟩ := hf i; rw [← hn]; exact (Infinite.natEmbedding (W j) n).property
        refine ⟨hprodM, fun c ↦ ?_⟩; have hk := hprodK c
        have hpow_m : (p ^ j.val) ^ (m' + 2) = p ^ (j.val * m) := by
          have hm_eq : m' + 2 = m := by omega
          rw [hm_eq, ← pow_mul]
        rw [hpow_m, hpow_id c] at hk
        simpa using hk
  exact Set.infinite_coe_iff.mp hS_inf (Set.finite_coe_iff.mpr (hNoInf S_res hS_comm))

private theorem exists_local_subring_with_noncentral {R : Type u} [NonUnitalRing R]
    {C : NonUnitalSubring R} (hCcomm : IsMulCommutative C) [Finite C]
    {S : NonUnitalSubring R}
    (hC_idem : ∀ e ∈ C, e * e = e → ∀ x ∈ S, e * x = x * e)
    (hC_nilp : ∀ z ∈ C, (∃ k : ℕ, powSucc k z = 0) → ∀ x ∈ S, z * x = x * z)
    (hC_split : ∀ b ∈ C, (∃ x ∈ S, b * x ≠ x * b) → (adRange S b).Infinite) :
    ∀ (n : ℕ) (e : R) (T₀ F : NonUnitalSubring R),
      Nat.card F = n → T₀ ≤ S → (T₀ : Set R).Infinite → F ≤ C ⊓ T₀ → e ∈ F → e * e = e →
      (∀ x ∈ T₀, e * x = x ∧ x * e = x) → (∀ x ∈ S, e * x * e ∈ T₀) →
      (∀ u ∈ F, e * u = u) → (∃ a₀ ∈ F, ∃ x ∈ S, a₀ * x ≠ x * a₀) →
      ∃ (e₁ : R) (T₁ F₁ : NonUnitalSubring R),
        T₁ ≤ T₀ ∧ (T₁ : Set R).Infinite ∧ F₁ ≤ C ⊓ T₁ ∧ e₁ ∈ F₁ ∧ e₁ * e₁ = e₁ ∧
        (∀ x ∈ T₁, e₁ * x = x ∧ x * e₁ = x) ∧
        (∀ u ∈ F, e₁ * u = u → u ∈ F₁) ∧
        (∀ u ∈ F₁, u * u = u → u = 0 ∨ u = e₁) ∧
        (∀ z ∈ F₁, (∀ y ∈ F₁, ¬ (∃ w ∈ F₁, z * w = e₁)) → ∀ x ∈ S, z * x = x * z) ∧
        (∃ a₁ ∈ F₁, ∃ x ∈ S, a₁ * x ≠ x * a₁) := by
  have hcommC : ∀ {x y : R}, x ∈ C → y ∈ C → x * y = y * x :=
    fun {x y} hx hy ↦ congrArg (Subtype.val : C → R) (hCcomm.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro e T₀ F hcard hT₀S hT₀_inf hFC heF he_idem he_id he_corner hFe ha₀
    have : Finite F := Finite.of_injective (fun z : F ↦ (⟨z.val, (hFC z.property).1⟩ : C))
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : C → R) h)
    by_cases hidem : ∃ u ∈ F, u * u = u ∧ u ≠ 0 ∧ u ≠ e
    · obtain ⟨u, huF, hu_idem, hu_ne0, hu_nee⟩ := hidem
      let v := e - u; have hvF : v ∈ F := sub_mem heF huF
      have hv_idem : v * v = v := by
        dsimp only [v]; rw [sub_mul, mul_sub, mul_sub, he_idem, hu_idem,
          (he_id u (hFC huF).2).1, (he_id u (hFC huF).2).2]; abel
      have huv_zero : u * v = 0 := by
        dsimp only [v]; rw [mul_sub, (he_id u (hFC huF).2).2, hu_idem, sub_self]
      have hvu_zero : v * u = 0 := by
        dsimp only [v]; rw [sub_mul, (he_id u (hFC huF).2).1, hu_idem, sub_self]
      obtain ⟨a₀, ha₀F, x₀, hx₀S, ha₀_nc⟩ := ha₀
      have hsplit_a : (u * a₀) * x₀ ≠ x₀ * (u * a₀) ∨ (v * a₀) * x₀ ≠ x₀ * (v * a₀) := by
        by_contra hboth; push Not at hboth; apply ha₀_nc
        have ha_eq : a₀ = u * a₀ + v * a₀ := by
          dsimp only [v]; rw [sub_mul, (he_id a₀ (hFC ha₀F).2).1, add_sub_cancel]
        rw [ha_eq, add_mul, mul_add, hboth.1, hboth.2]
      suffices hstep : ∀ (w w' : R), w ∈ F → w' ∈ F → w * w = w → w' ≠ 0 → w * w' = 0 →
          (∃ x ∈ S, (w * a₀) * x ≠ x * (w * a₀)) →
          ∃ (e₁ : R) (T₁ F₁ : NonUnitalSubring R),
            T₁ ≤ T₀ ∧ (T₁ : Set R).Infinite ∧ F₁ ≤ C ⊓ T₁ ∧ e₁ ∈ F₁ ∧ e₁ * e₁ = e₁ ∧
            (∀ x ∈ T₁, e₁ * x = x ∧ x * e₁ = x) ∧ (∀ u ∈ F, e₁ * u = u → u ∈ F₁) ∧
            (∀ u ∈ F₁, u * u = u → u = 0 ∨ u = e₁) ∧
            (∀ z ∈ F₁, (∀ y ∈ F₁, ¬ (∃ k ∈ F₁, z * k = e₁)) → ∀ x ∈ S, z * x = x * z) ∧
            (∃ a₁ ∈ F₁, ∃ x ∈ S, a₁ * x ≠ x * a₁) by
        rcases hsplit_a with hu_nc | hv_nc
        · exact hstep u v huF hvF hu_idem (sub_ne_zero.mpr (Ne.symm hu_nee)) huv_zero
            ⟨x₀, hx₀S, hu_nc⟩
        · exact hstep v u hvF huF hv_idem hu_ne0 hvu_zero ⟨x₀, hx₀S, hv_nc⟩
      intro w w' hwF hw'F hw_idem hw'_ne0 hww' hwa_nc
      have hw_cent_S : ∀ x ∈ S, w * x = x * w := hC_idem w (hFC hwF).1 hw_idem
      have hw_e : w * e = w ∧ e * w = w := ⟨(he_id w (hFC hwF).2).2, (he_id w (hFC hwF).2).1⟩
      let T₁ := subringFilter T₀ (fun x ↦ w * x = x) (mul_zero w)
        (fun hx hy ↦ by rw [mul_add, hx, hy]) (fun hx ↦ by rw [mul_neg, hx])
        (fun _ _ hx _ ↦ by rw [← mul_assoc, hx])
      have hwe_of : ∀ x ∈ S, w * (e * x * e) = w * x := fun x hxS ↦ by
        calc w * (e * x * e) = ((w * e) * x) * e := by simp only [mul_assoc]
          _ = (w * x) * e := by rw [hw_e.1]
          _ = (x * w) * e := by rw [hw_cent_S x hxS]
          _ = x * (w * e) := mul_assoc _ _ _
          _ = x * w := by rw [hw_e.1]
          _ = w * x := (hw_cent_S x hxS).symm
      have hw_a : w * (w * a₀) = w * a₀ := by rw [← mul_assoc, hw_idem]
      have ha_w : (w * a₀) * w = w * a₀ := by
        rw [mul_assoc, hcommC (hFC ha₀F).1 (hFC hwF).1, ← mul_assoc, hw_idem]
      have hT₁_inf : (T₁ : Set R).Infinite := by
        by_contra hfin; have hfinSet : (T₁ : Set R).Finite := Set.not_infinite.mp hfin
        have had_sub : adRange S (w * a₀) ⊆ (T₁ : Set R) := by
          rintro _ ⟨x, rfl⟩
          have hew : (e * x.val * e) * w = x.val * w := by
            rw [← hw_cent_S _ (hT₀S
                (he_corner x.val x.property)), hwe_of x.val x.property, hw_cent_S x.val x.property]
          have hcomm_eq : (w * a₀) * x.val - x.val * (w * a₀) =
              (w * a₀) * (e * x.val * e) - (e * x.val * e) * (w * a₀) := by
            calc (w * a₀) * x.val - x.val * (w * a₀)
                  = ((w * a₀) * w) * x.val - x.val * (w * (w * a₀)) := by rw [ha_w, hw_a]
              _ = (w * a₀) * (w * x.val) - (x.val * w) * (w * a₀) := by simp only [mul_assoc]
              _ = (w * a₀) * (w * (e * x.val * e)) - ((e * x.val * e) * w) * (w * a₀) := by
                  rw [hwe_of x.val x.property, hew]
              _ = ((w * a₀) * w) * (e * x.val * e) - (e * x.val * e) * (w * (w * a₀)) := by
                  simp only [mul_assoc]
              _ = (w * a₀) * (e * x.val * e) - (e * x.val * e) * (w * a₀) := by rw [ha_w, hw_a]
          change (w * a₀) * x.val - x.val * (w * a₀) ∈ T₁; rw [hcomm_eq]
          refine ⟨sub_mem (mul_mem (hFC (mul_mem hwF ha₀F)).2 (he_corner x.val x.property))
            (mul_mem (he_corner x.val x.property) (hFC (mul_mem hwF ha₀F)).2), ?_⟩
          dsimp only
          calc w * ((w * a₀) * (e * x.val * e) - (e * x.val * e) * (w * a₀))
                = (w * (w * a₀)) * (e * x.val * e) - (w * (e * x.val * e)) * (w * a₀) := by
                  rw [mul_sub, ← mul_assoc w (w * a₀), ← mul_assoc w (e * x.val * e)]
              _ = (w * a₀) * (e * x.val * e) - (x.val * w) * (w * a₀) := by
                  rw [hw_a, hwe_of x.val x.property, hw_cent_S x.val x.property]
              _ = (w * a₀) * (e * x.val * e) - ((e * x.val * e) * w) * (w * a₀) := by rw [hew]
              _ = (w * a₀) * (e * x.val * e) - (e * x.val * e) * (w * (w * a₀)) := by
                  simp only [mul_assoc]
              _ = (w * a₀) * (e * x.val * e) - (e * x.val * e) * (w * a₀) := by rw [hw_a]
        exact hC_split (w * a₀) (mul_mem (hFC hwF).1 (hFC ha₀F).1) hwa_nc (hfinSet.subset had_sub)
      let F₁ := subringFilter F (fun z ↦ w * z = z) (mul_zero w)
        (fun hx hy ↦ by rw [mul_add, hx, hy]) (fun hx ↦ by rw [mul_neg, hx])
        (fun _ _ hx _ ↦ by rw [← mul_assoc, hx])
      have : Finite F₁ := Finite.of_injective (fun z : F₁ ↦ (⟨z.val, z.property.1⟩ : F))
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : F → R) h)
      have : Fintype F := Fintype.ofFinite F; have : Fintype F₁ := Fintype.ofFinite F₁
      have hcard_lt : Nat.card F₁ < Nat.card F := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        refine Fintype.card_lt_of_injective_not_surjective (fun z : F₁ ↦
            (⟨z.val, z.property.1⟩ : F))
          (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : F → R) h)) fun hsurj ↦ ?_
        obtain ⟨⟨z, _, hwz⟩, hz_eq⟩ := hsurj ⟨w', hw'F⟩
        have hval : z = w' := congrArg (Subtype.val : F → R) hz_eq
        rw [hval, hww'] at hwz; exact hw'_ne0 hwz.symm
      obtain ⟨e₁, T₂, F₂, hT₂T₁, hT₂_inf, hF₂CT₂, he₁F₂, he₁_idem, he₁_id, hF₁_sub, hF₂_idem,
        hF₂_nilp, ha₁⟩ :=
        ih (Nat.card F₁) (hcard ▸ hcard_lt) w T₁ F₁ rfl
          (fun _ hx ↦ hT₀S hx.1) hT₁_inf (fun _ hz ↦ ⟨(hFC hz.1).1, (hFC hz.1).2, hz.2⟩)
          ⟨hwF, hw_idem⟩ hw_idem (fun _ hx ↦ ⟨hx.2, (hw_cent_S _ (hT₀S hx.1)).symm.trans hx.2⟩)
          (fun x hxS ↦ by
            have hwxw : w * x * w = e * (w * x * w) * e := by
              calc w * x * w = (e * w) * x * (w * e) := by rw [hw_e.2, hw_e.1]
                _ = e * (w * x * w) * e := by simp only [mul_assoc]
            refine ⟨hwxw ▸ he_corner (w * x * w)
              (mul_mem (mul_mem (hT₀S (hFC hwF).2) hxS) (hT₀S (hFC hwF).2)), ?_⟩
            calc w * (w * x * w) = (w * w) * x * w := by simp only [mul_assoc]
              _ = w * x * w := by rw [hw_idem])
          (fun _ hz ↦ hz.2) ⟨w * a₀, ⟨mul_mem hwF ha₀F, hw_a⟩, hwa_nc⟩
      refine ⟨e₁, T₂, F₂, fun _ hx ↦ (hT₂T₁ hx).1, hT₂_inf, hF₂CT₂, he₁F₂, he₁_idem, he₁_id,
        fun u huF he₁u ↦ hF₁_sub u ⟨huF, by
          dsimp only; rw [← he₁u, ← mul_assoc, (hT₂T₁ (hF₂CT₂ he₁F₂).2).2]⟩ he₁u,
        hF₂_idem, hF₂_nilp, ha₁⟩
    · push Not at hidem
      refine ⟨e, T₀, F, le_rfl, hT₀_inf, hFC, heF, he_idem, he_id, fun _ hu _ ↦ hu,
        fun u hu hu_idem ↦ by
          by_cases hu0 : u = 0
          · exact Or.inl hu0
          · exact Or.inr (hidem u hu hu_idem hu0),
        ?_, ha₀⟩
      intro z hzF hnot_unit
      obtain ⟨N, u, huF, hu_idem, hu_pow⟩ := exists_idempotent_of_finite hzF
      have hex_zero : ∃ k : ℕ, powSucc k z = 0 := by
        rcases eq_or_ne u 0 with hu0 | hu_ne0
        · exact ⟨N, hu_pow.trans hu0⟩
        · have hu_eq_e : u = e := hidem u huF hu_idem hu_ne0
          exfalso; cases hN : N with
          | zero =>
            have hze : z = e := by simpa [hN] using hu_pow.trans hu_eq_e
            exact hnot_unit e heF ⟨e, heF, by rw [hze, he_idem]⟩
          | succ M =>
            have hmul : z * powSucc M z = e := by
              rw [(powSucc_commute_self z M).eq]; simpa [hN] using hu_pow.trans hu_eq_e
            exact hnot_unit (powSucc M z) (powSucc_mem hzF M) ⟨powSucc M z, powSucc_mem hzF M, hmul⟩
      exact hC_nilp z (hFC hzF).1 hex_zero

private theorem exists_strictly_larger_centralIn {R : Type u} [NonUnitalRing R]
    (hNoInf : ∀ S : NonUnitalSubring R, IsMulCommutative S → Finite S)
    {C : NonUnitalSubring R} (hCcomm : IsMulCommutative C) [Finite C]
    (hCmax : ∀ D : NonUnitalSubring R, IsMulCommutative D → C ≤ D → D = C)
    {S : NonUnitalSubring R} (hCS : C ≤ S) (hS_inf : (S : Set R).Infinite) :
    ∃ S' : NonUnitalSubring R, C ≤ S' ∧ S' ≤ S ∧ (S' : Set R).Infinite ∧
      ∃ c ∈ C, (∃ x ∈ S, c * x ≠ x * c) ∧ (∀ x ∈ S', c * x = x * c) := by
  classical
  have hcommC : ∀ {x y : R}, x ∈ C → y ∈ C → x * y = y * x :=
    fun {x y} hx hy ↦ congrArg (Subtype.val : C → R) (hCcomm.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  by_contra hnoStep; push Not at hnoStep
  have hsq : ∀ b ∈ C, (adRange S (b * b)).Finite → (adRange S b).Finite := fun b hbC hb2 ↦ by
    by_contra hb_inf
    have hinf_b : (adRange S b).Infinite := hb_inf
    have hcent_inf := infinite_inf_centralizer_of_sq_central hNoInf (hCS hbC) hb2 hinf_b
    have hC_le : C ≤ S ⊓ centralizerSubring R b :=
      fun z hz ↦ ⟨hCS hz, mem_centralizerSubring_iff.mpr (hcommC hbC hz)⟩
    obtain ⟨_, ⟨x, rfl⟩, hy0⟩ := (hinf_b.sdiff (Set.finite_singleton (0 : R))).nonempty
    have hnc : b * x.val ≠ x.val * b := fun h ↦ hy0 (Set.mem_singleton_iff.mpr (sub_eq_zero.mpr h))
    obtain ⟨z, hz, hnc_z⟩ :=
      hnoStep (S ⊓ centralizerSubring R b) hC_le inf_le_left hcent_inf b hbC ⟨x.val, x.property,
          hnc⟩
    exact hnc_z (mem_centralizerSubring_iff.mp hz.2)
  have hnilp : ∀ z ∈ C, (∃ k : ℕ, powSucc k z = 0) → (adRange S z).Finite := fun z hzC ⟨k, hk⟩ ↦ by
    have hpow2 : ∀ t : ℕ, (adRange S (powSucc (2 ^ t - 1) z)).Finite → (adRange S z).Finite := by
      intro t; induction t with
      | zero => simp
      | succ t iht =>
        intro hfin; apply iht; apply hsq _ (powSucc_mem hzC _)
        have h2t : (2 ^ t - 1) + (2 ^ t - 1) + 1 = 2 ^ (t + 1) - 1 := by
          have : 1 ≤ 2 ^ t := Nat.one_le_two_pow; rw [pow_succ']; omega
        rwa [← powSucc_add, h2t]
    apply hpow2 (k + 1)
    have hle : k ≤ 2 ^ (k + 1) - 1 := by
      have : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self; omega
    rw [powSucc_eq_zero_of_le hk _ hle]; exact finite_adRange_zero S
  let C_good := subringFilter C (fun c ↦ (adRange S c).Finite) (finite_adRange_zero S)
    (fun ha hb ↦ finite_adRange_add ha hb) (fun ha ↦ finite_adRange_neg ha)
    (fun _ _ ha hb ↦ finite_adRange_mul ha hb)
  have hex_bad : ∃ c ∈ C, (adRange S c).Infinite := by
    by_contra hnot; push Not at hnot
    have : ∀ c : C, Fintype (adRange S c.val) := fun c ↦ (hnot c.val c.property).fintype
    have : Infinite S := hS_inf.to_subtype
    obtain ⟨x₀, hx₀Inf⟩ := exists_infinite_diff_fiber
      (fun x : S ↦ (fun c : C ↦ (⟨c.val * x.val - x.val * c.val, ⟨x, rfl⟩⟩ : adRange S c.val)))
    let Z_C : Set R := {z ∈ S | ∀ c ∈ C, c * z = z * c}
    let φ : {x : S // (fun c : C ↦ (⟨c.val * x.val - x.val * c.val, ⟨x, rfl⟩⟩ : adRange S c.val)) =
        fun c : C ↦ ⟨c.val * x₀.val - x₀.val * c.val, ⟨x₀, rfl⟩⟩} → R := fun x ↦ x.val.val - x₀.val
    have hZC_inf : Z_C.Infinite :=
      (Set.infinite_range_of_injective (f := φ) fun x₁ x₂ h ↦
        Subtype.ext (Subtype.ext (sub_left_inj.mp h))).mono (Set.range_subset_iff.mpr fun x ↦ by
        refine ⟨sub_mem x.val.property x₀.property, fun c hcC ↦ ?_⟩
        have h1 : c * x.val.val - x.val.val * c = c * x₀.val - x₀.val * c :=
          congrArg Subtype.val (congrFun x.property ⟨c, hcC⟩)
        rw [mul_sub, sub_mul]
        have heq : (c * x.val.val - c * x₀.val) - (x.val.val * c - x₀.val * c) =
            (c * x.val.val - x.val.val * c) - (c * x₀.val - x₀.val * c) := by abel
        exact sub_eq_zero.mp (heq.trans (sub_eq_zero.mpr h1)))
    obtain ⟨x_ext, hxZC, hxC⟩ := (hZC_inf.sdiff (C : Set R).toFinite).nonempty
    let D : NonUnitalSubring R := NonUnitalSubring.closure (insert x_ext (C : Set R))
    have hDcomm : IsMulCommutative D := by
      refine NonUnitalSubring.isMulCommutative_closure ?_
      rintro a (rfl | ha) b (rfl | hb) _
      · exact Commute.refl _
      · exact (hxZC.2 b hb).symm
      · exact hxZC.2 a ha
      · exact hcommC ha hb
    exact hxC ((hCmax D hDcomm fun _ hz ↦ NonUnitalSubring.subset_closure (Or.inr hz)) ▸
      NonUnitalSubring.subset_closure (Or.inl rfl))
  have : Finite C_good := Finite.of_injective (fun z : C_good ↦ (⟨z.val, z.property.1⟩ : C))
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : C → R) h)
  have : Fintype C_good := Fintype.ofFinite C_good
  let T_of (s : Finset C_good) : NonUnitalSubring R := S ⊓ ⨅ c ∈ s, centralizerSubring R c.val
  let S₀ : NonUnitalSubring R := T_of Finset.univ
  have hS₀_props : C ≤ S₀ ∧ (S₀ : Set R).Infinite ∧
      (∀ b ∈ C, (adRange S₀ b).Finite → (adRange S b).Finite) := by
    suffices hfinset : ∀ (s : Finset C_good),
        C ≤ T_of s ∧ ((T_of s : NonUnitalSubring R) : Set R).Infinite ∧
        (∀ b ∈ C, (adRange (T_of s) b).Finite → (adRange S b).Finite) from hfinset Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty =>
      have hemp : T_of ∅ = S := by simp [T_of]
      rw [hemp]; exact ⟨hCS, hS_inf, fun _ _ h ↦ h⟩
    | insert a s ha ih =>
      obtain ⟨hCT, hTinf, hTfin⟩ := ih
      have hins : T_of (insert a s) = T_of s ⊓ centralizerSubring R a.val := by
        ext x; simp [T_of, mem_centralizerSubring_iff]; tauto
      have haT : (adRange (T_of s) a.val).Finite :=
          a.property.2.subset (adRange_mono inf_le_left a.val)
      rw [hins]
      exact ⟨fun z hz ↦ ⟨hCT hz, mem_centralizerSubring_iff.mpr (hcommC a.property.1 hz)⟩,
        infinite_inf_centralizer hTinf haT,
        fun b hbC hb_fin ↦ hTfin b hbC (finite_adRange_of_inf_centralizer haT hb_fin)⟩
  obtain ⟨hCS₀, hS₀_inf, hS₀_ad⟩ := hS₀_props
  have hS₀_le : S₀ ≤ S := inf_le_left
  obtain ⟨c₀, hc₀C, hc₀_inf⟩ := hex_bad
  obtain ⟨N, e, heC, he_idem, he_pow⟩ := exists_idempotent_of_finite hc₀C
  have he_good : e ∈ C_good := ⟨heC, finite_adRange_of_idempotent hNoInf S he_idem⟩
  have he_cent_S₀ : ∀ x ∈ S₀, e * x = x * e := fun x hx ↦ mem_centralizerSubring_iff.mp
    ((NonUnitalSubring.mem_iInf.mp ((NonUnitalSubring.mem_iInf.mp hx.2) ⟨e, he_good⟩))
      (Finset.mem_univ _))
  have hce_comm : Commute c₀ e := hcommC hc₀C heC
  have hsub_good : c₀ - c₀ * e ∈ C_good :=
    ⟨sub_mem hc₀C (mul_mem hc₀C heC), hnilp _ (sub_mem hc₀C (mul_mem hc₀C heC))
      ⟨N, by rw [powSucc_sub_mul_idempotent hce_comm he_idem, he_pow, he_idem, sub_self]⟩⟩
  let a₀ := c₀ * e; have ha₀C : a₀ ∈ C := mul_mem hc₀C heC
  have ha₀_bad : a₀ ∉ C_good := fun ha₀_good ↦
    hc₀_inf ((sub_add_cancel c₀ (c₀ * e) ▸ add_mem hsub_good ha₀_good).2)
  have ha₀_nc_S₀ : ∃ x ∈ S₀, a₀ * x ≠ x * a₀ := by
    by_contra hcomm; push Not at hcomm
    exact ha₀_bad ⟨ha₀C, hS₀_ad a₀ ha₀C ((Set.finite_singleton (0 : R)).subset
      (by rintro _ ⟨x, rfl⟩; simp [hcomm x.val x.property]))⟩
  let I₀ : Set R := Set.range (fun x : S₀ ↦ x.val - e * x.val * e)
  by_cases hI₀_inf : I₀.Infinite
  · let S' : NonUnitalSubring R := NonUnitalSubring.closure (I₀ ∪ (C : Set R))
    have ha₀_cent_S' : ∀ x ∈ S', a₀ * x = x * a₀ := fun x hx ↦ by
      refine NonUnitalSubring.closure_induction (fun z hz ↦ ?_) (by simp)
        (fun _ _ _ _ hu hv ↦ by rw [mul_add, add_mul, hu, hv])
        (fun _ _ hu ↦ by rw [mul_neg, neg_mul, hu])
        (fun _ _ _ _ hu hv ↦ by rw [← mul_assoc, hu, mul_assoc, hv, mul_assoc]) hx
      rcases hz with ⟨y, rfl⟩ | hzC
      · have hey : e * (y.val - e * y.val * e) = 0 := by
          calc e * (y.val - e * y.val * e) = e * y.val - (e * e) * (y.val * e) := by
                rw [mul_sub]; simp only [mul_assoc]
            _ = e * y.val - (e * y.val) * e := by rw [he_idem, ← mul_assoc e y.val e]
            _ = e * y.val - (y.val * e) * e := by rw [he_cent_S₀ y.val y.property]
            _ = e * y.val - y.val * (e * e) := by rw [mul_assoc y.val e e]
            _ = 0 := by rw [he_idem, ← he_cent_S₀ y.val y.property, sub_self]
        have hye : (y.val - e * y.val * e) * e = 0 := by
          calc (y.val - e * y.val * e) * e = y.val * e - (e * y.val) * (e * e) := by
                rw [sub_mul]; simp only [mul_assoc]
            _ = 0 := by rw [he_idem, he_cent_S₀ y.val y.property, mul_assoc y.val e e, he_idem,
                sub_self]
        dsimp only [a₀]; rw [mul_assoc, hey, mul_zero, hce_comm.eq, ← mul_assoc, hye, zero_mul]
      · exact hcommC ha₀C hzC
    obtain ⟨x₁, hx₁S₀, ha₀_nc1⟩ := ha₀_nc_S₀
    obtain ⟨z, hz, hnc_z⟩ :=
      hnoStep S' (Set.subset_union_right.trans NonUnitalSubring.subset_closure)
        (NonUnitalSubring.closure_le.mpr (Set.union_subset (by
          rintro _ ⟨x, rfl⟩
          exact hS₀_le (sub_mem x.property (mul_mem (mul_mem (hCS₀ heC) x.property)
              (hCS₀ heC)))) hCS))
        (hI₀_inf.mono (Set.subset_union_left.trans NonUnitalSubring.subset_closure))
        a₀ ha₀C ⟨x₁, hS₀_le hx₁S₀, ha₀_nc1⟩
    exact hnc_z (ha₀_cent_S' z hz)
  · have hI₀_fin : I₀.Finite := Set.not_infinite.mp hI₀_inf
    let T_init := subringFilter S₀ (fun x ↦ e * x = x ∧ x * e = x) ⟨mul_zero e, zero_mul e⟩
      (fun hx hy ↦ ⟨by rw [mul_add, hx.1, hy.1], by rw [add_mul, hx.2, hy.2]⟩)
      (fun hx ↦ ⟨by rw [mul_neg, hx.1], by rw [neg_mul, hx.2]⟩)
      (fun _ _ hx hy ↦ ⟨by rw [← mul_assoc, hx.1], by rw [mul_assoc, hy.2]⟩)
    have hT_init_inf : (T_init : Set R).Infinite := by
      by_contra hT_fin; exact hS₀_inf ((hI₀_fin.add (Set.not_infinite.mp hT_fin)).subset fun x hx ↦
        ⟨x - e * x * e, ⟨⟨x, hx⟩, rfl⟩, e * x * e, ⟨mul_mem (mul_mem (hCS₀ heC) hx) (hCS₀ heC),
          by calc e * (e * x * e) = (e * e) * (x * e) := by simp only [mul_assoc]
               _ = e * x * e := by rw [he_idem, mul_assoc],
          by rw [mul_assoc (e * x), he_idem]⟩, sub_add_cancel _ _⟩)
    let F_init := subringFilter C (fun z ↦ e * z = z) (mul_zero e)
      (fun hx hy ↦ by rw [mul_add, hx, hy]) (fun hx ↦ by rw [mul_neg, hx])
      (fun _ _ hx _ ↦ by rw [← mul_assoc, hx])
    have hxS₀_cent : ∀ (c : C_good) (x : R), x ∈ S₀ → c.val * x = x * c.val := fun c x hxS₀ ↦
      mem_centralizerSubring_iff.mp
        ((NonUnitalSubring.mem_iInf.mp ((NonUnitalSubring.mem_iInf.mp hxS₀.2) c))
          (Finset.mem_univ c))
    have hC_idem : ∀ u ∈ C, u * u = u → ∀ x ∈ S₀, u * x = x * u := fun u huC hu_idem x hxS₀ ↦
      hxS₀_cent ⟨u, huC, finite_adRange_of_idempotent hNoInf S hu_idem⟩ x hxS₀
    have hC_nilp : ∀ z ∈ C, (∃ k : ℕ, powSucc k z = 0) → ∀ x ∈ S₀, z * x = x * z :=
      fun z hzC hzn x hxS₀ ↦ hxS₀_cent ⟨z, hzC, hnilp z hzC hzn⟩ x hxS₀
    have hC_split : ∀ b ∈ C, (∃ x ∈ S₀, b * x ≠ x * b) → (adRange S₀ b).Infinite :=
      fun b hbC ⟨x, hxS₀, hnc⟩ hfin ↦ hnc (hxS₀_cent ⟨b, hbC, hS₀_ad b hbC hfin⟩ x hxS₀)
    obtain ⟨e₁, T₁, F₁, hT₁T_init, hT₁_inf, hF₁CT₁, he₁F₁, he₁_idem, he₁_id, hF₁_sub, hF₁_idem,
      hF₁_nilp, a₁, ha₁F₁, x₁, hx₁S₀, ha₁_nc⟩ :=
      exists_local_subring_with_noncentral hCcomm hC_idem hC_nilp hC_split
        (Nat.card F_init) e T_init F_init rfl (fun _ hx ↦ hx.1) hT_init_inf
        (fun _ hz ↦ ⟨hz.1, hCS₀ hz.1, hz.2, (hcommC heC hz.1).symm.trans hz.2⟩)
        ⟨heC, he_idem⟩ he_idem (fun _ hx ↦ hx.2)
        (fun x hxS₀ ↦ ⟨mul_mem (mul_mem (hCS₀ heC) hxS₀) (hCS₀ heC),
          by calc e * (e * x * e) = (e * e) * (x * e) := by simp only [mul_assoc]
               _ = e * x * e := by rw [he_idem, mul_assoc],
          by rw [mul_assoc (e * x), he_idem]⟩)
        (fun _ hz ↦ hz.2)
        ⟨a₀, ⟨ha₀C, by dsimp only [a₀]; rw [← he_cent_S₀ c₀ (hCS₀ hc₀C), ← mul_assoc, he_idem]⟩,
          ha₀_nc_S₀⟩
    have hT₁S₀ : T₁ ≤ S₀ := fun _ hx ↦ (hT₁T_init hx).1
    let instCR : CommRing F₁ :=
      { F₁.toNonUnitalRing with
        mul_comm := fun a b ↦ Subtype.ext (hcommC (hF₁CT₁ a.property).1 (hF₁CT₁ b.property).1)
        one := ⟨e₁, he₁F₁⟩, one_mul := fun a ↦ Subtype.ext (he₁_id a.val (hF₁CT₁ a.property).2).1
        mul_one := fun a ↦ Subtype.ext (he₁_id a.val (hF₁CT₁ a.property).2).2
        natCast := fun n ↦ n • ⟨e₁, he₁F₁⟩, natCast_zero := zero_nsmul _
        natCast_succ := fun n ↦ succ_nsmul _ _
        intCast := fun n ↦ n • ⟨e₁, he₁F₁⟩, intCast_ofNat := fun n ↦ natCast_zsmul _ _
        intCast_negSucc := fun n ↦ negSucc_zsmul _ _ }
    let _ : CommRing F₁ := instCR
    have hOneF₁ : ((1 : F₁) : R) = e₁ := rfl
    have : Finite F₁ := Finite.of_injective (fun z : F₁ ↦ (⟨z.val, (hF₁CT₁ z.property).1⟩ : C))
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : C → R) h)
    have : Nontrivial F₁ := ⟨⟨⟨e₁, he₁F₁⟩, 0, fun h ↦ ha₁_nc (by
      have he₁0 : e₁ = 0 := congrArg (Subtype.val : F₁ → R) h
      have ha₁0 : a₁ = 0 := by rw [← (he₁_id a₁ (hF₁CT₁ ha₁F₁).2).1, he₁0, zero_mul]
      simp [ha₁0])⟩⟩
    have hF₁_nonunit_nilp : ∀ u : F₁, ¬ IsUnit u → ∃ k : ℕ, powSucc k u.val = 0 := by
      intro u hnu
      obtain ⟨N, v, hvF₁, hv_idem, hv_pow⟩ := exists_idempotent_of_finite u.property
      rcases hF₁_idem v hvF₁ hv_idem with hv0 | hve
      · exact ⟨N, hv_pow.trans hv0⟩
      · exfalso; cases hN : N with
        | zero =>
          have hue : u = 1 := Subtype.ext ((by simpa [hN] using hv_pow.trans hve : u.val = e₁).trans
            hOneF₁.symm)
          exact hnu (hue ▸ isUnit_one)
        | succ M =>
          have hmul : u * ⟨powSucc M u.val, powSucc_mem u.property M⟩ = 1 := by
            ext; change u.val * powSucc M u.val = (1 : F₁).val
            rw [(powSucc_commute_self u.val M).eq, hOneF₁]; simpa [hN] using hv_pow.trans hve
          exact hnu (isUnit_iff_exists_inv.mpr ⟨⟨powSucc M u.val, powSucc_mem u.property M⟩, hmul⟩)
    have hpow_eq : ∀ (r : ℕ) (z : F₁), (z ^ (r + 1)).val = powSucc r z.val := fun r z ↦ by
      induction r with
      | zero => simp [powSucc]
      | succ r ihr => rw [pow_succ]; change (z ^ (r + 1)).val * z.val = _; rw [ihr, powSucc_succ]
    have hF₁_local : IsLocalRing F₁ := by
      refine IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add fun {x y} hxy ↦ ?_
      by_contra hboth; push Not at hboth
      obtain ⟨kx, hkx⟩ := hF₁_nonunit_nilp x hboth.1; obtain ⟨ky, hky⟩ := hF₁_nonunit_nilp y hboth.2
      have hx_pow : x ^ (kx + 1) = 0 := Subtype.ext ((hpow_eq kx x).trans hkx)
      have hy_pow : y ^ (ky + 1) = 0 := Subtype.ext ((hpow_eq ky y).trans hky)
      have hsum_zero : (x + y) ^ (kx + ky + 2) = 0 := by
        rw [add_pow]; refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi_le : i ≤ kx + ky + 2 := Finset.mem_range_succ_iff.mp hi
        by_cases hix : kx + 1 ≤ i
        · obtain ⟨d, rfl⟩ : ∃ d, i = (kx + 1) + d := ⟨i - (kx + 1), by omega⟩
          rw [pow_add, hx_pow, zero_mul, zero_mul, zero_mul]
        · obtain ⟨d, hd⟩ : ∃ d, kx + ky + 2 - i = (ky + 1) + d :=
            ⟨kx + ky + 2 - i - (ky + 1), by omega⟩
          rw [hd, pow_add, hy_pow, zero_mul, mul_zero, zero_mul]
      exact not_isUnit_zero (hsum_zero ▸ hxy.pow _)
    have : IsLocalRing F₁ := hF₁_local
    let 𝕜 := IsLocalRing.ResidueField F₁; have : Finite 𝕜 := Quotient.finite _; let p := ringChar 𝕜
    have hp_prime : Nat.Prime p :=
      (CharP.char_is_prime_or_zero 𝕜 p).resolve_right (CharP.char_ne_zero_of_finite 𝕜 p)
    have : Fact (Nat.Prime p) := ⟨hp_prime⟩
    have hp_max : (p : F₁) ∈ IsLocalRing.maximalIdeal F₁ := by
      rw [← IsLocalRing.ker_residue, RingHom.mem_ker, map_natCast, CharP.cast_eq_zero 𝕜 p]
    obtain ⟨kp, hkp⟩ := hF₁_nonunit_nilp (p : F₁)
      (fun hu ↦ (IsLocalRing.notMem_maximalIdeal.mpr hu) hp_max)
    have hp_ann_T₁ : ∀ x ∈ T₁, (p ^ (kp + 1)) • x = 0 := fun x hx ↦ by
      have hpe : (p ^ (kp + 1)) • e₁ = 0 := by
        have hcast : ∀ (r : ℕ), ((p : F₁) ^ (r + 1)).val = (p ^ (r + 1)) • e₁ := fun r ↦ by
          have hp_coe : ((p : F₁) : R) = p • e₁ := rfl
          induction r with
          | zero => rw [zero_add, pow_one, pow_one, hp_coe]
          | succ r ihr =>
            rw [pow_succ]; change ((p : F₁) ^ (r + 1)).val * ((p : F₁) : R) = _
            rw [ihr, hp_coe, smul_mul_assoc, mul_smul_comm, he₁_idem, ← mul_smul, ← pow_succ]
        rw [← hcast kp, hpow_eq, hkp]
      calc (p ^ (kp + 1)) • x = (p ^ (kp + 1)) • (e₁ * x) := by rw [(he₁_id x hx).1]
        _ = ((p ^ (kp + 1)) • e₁) * x := (smul_mul_assoc _ _ _).symm
        _ = 0 := by rw [hpe, zero_mul]
    let Ip : ℕ → Set R := fun r ↦ {x ∈ T₁ | (p ^ r) • x = 0}
    have hex_rp : ∃ r : ℕ, (Ip (r + 1)).Infinite := by
      have heq : Ip (kp + 1) = (T₁ : Set R) := by
        ext x; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hp_ann_T₁ x h⟩⟩
      exact ⟨kp, heq ▸ hT₁_inf⟩
    let rp := Nat.find hex_rp; have hrp_inf : (Ip (rp + 1)).Infinite := Nat.find_spec hex_rp
    have hrp_fin : (Ip rp).Finite := by
      cases hrp : rp with
      | zero => refine (Set.finite_singleton (0 : R)).subset ?_; rintro x ⟨_, hx0⟩; simpa using hx0
      | succ r' => exact Set.not_infinite.mp (Nat.find_min hex_rp (by omega : r' < rp))
    let Mp := subringFilter T₁ (fun y ↦ p • y = 0) (smul_zero p)
      (fun hx hy ↦ by rw [smul_add, hx, hy, add_zero]) (fun hx ↦ by rw [smul_neg, hx, neg_zero])
      (fun _ _ hx _ ↦ by rw [← smul_mul_assoc, hx, zero_mul])
    have hMp_inf : (Mp : Set R).Infinite := by
      have : Fintype (Ip rp) := hrp_fin.fintype
      let g_smul : Ip (rp + 1) → R := fun x ↦ (p ^ rp) • x.val
      have hsub_Mp : Set.range g_smul ⊆ (Mp : Set R) := by
        rintro _ ⟨x, rfl⟩; refine ⟨T₁.nsmul_mem x.property.1 _, ?_⟩
        dsimp only [g_smul]; rw [← mul_smul, ← pow_succ', x.property.2]
      have hfib_fin : ∀ z : Set.range g_smul, (Set.rangeFactorization g_smul ⁻¹' {z}).Finite :=
        fun z ↦ by
          obtain ⟨x₀, hx₀⟩ := z.property
          change (p ^ rp) • x₀.val = z.val at hx₀
          refine Finite.of_injective (fun x : (Set.rangeFactorization g_smul ⁻¹' {z}) ↦
            (⟨x.val.val - x₀.val, sub_mem x.val.property.1 x₀.property.1, by
              have hx1 : (p ^ rp) • x.val.val = z.val :=
                congrArg (Subtype.val : Set.range g_smul → R) x.property
              rw [smul_sub, hx1, hx₀, sub_self]⟩ : Ip rp)) fun x₁ x₂ h ↦
            Subtype.ext (Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h)))
      have hrange_inf : (Set.range g_smul).Infinite := by
        by_contra hfin_r; have : Fintype (Set.range g_smul) := (Set.not_infinite.mp hfin_r).fintype
        have huniv_fin : (Set.univ : Set (Ip (rp + 1))).Finite := by
          rw [← Set.preimage_univ (f := Set.rangeFactorization g_smul),
            ← Set.iUnion_of_singleton_coe (Set.univ : Set (Set.range g_smul)), Set.preimage_iUnion]
          exact Set.finite_iUnion fun z ↦ hfib_fin z
        exact hrp_inf.to_subtype.not_finite (Set.finite_univ_iff.mp huniv_fin)
      exact hrange_inf.mono hsub_Mp
    let 𝔪 := IsLocalRing.maximalIdeal F₁; have : Fintype 𝔪 := Fintype.ofFinite 𝔪
    have hnilp_m : ∀ m : 𝔪, ∃ k : ℕ, powSucc k m.val.val = 0 := fun m ↦
      hF₁_nonunit_nilp m.val (fun (hu : IsUnit m.val) ↦
        (IsLocalRing.notMem_maximalIdeal.mpr hu) m.property)
    let max_exp : ℕ := ∑ m : 𝔪, (Classical.choose (hnilp_m m) + 1) + 1
    let Ann : ℕ → NonUnitalSubring R := fun r ↦ subringFilter Mp
      (fun y ↦ ∀ seq : Fin r → 𝔪, (Finset.univ.prod (fun i : Fin r ↦ (seq i).val)).val * y = 0)
      (fun _ ↦ mul_zero _) (fun hx hy seq ↦ by rw [mul_add, hx seq, hy seq, add_zero])
      (fun hx seq ↦ by rw [mul_neg, hx seq, neg_zero])
      (fun _ _ hx _ seq ↦ by rw [← mul_assoc, hx seq, zero_mul])
    have hex_rm : ∃ r : ℕ, (Ann (r + 1) : Set R).Infinite := by
      refine ⟨max_exp, hMp_inf.mono fun y hy ↦ ⟨hy, fun seq ↦ ?_⟩⟩
      have hprod_zero : Finset.univ.prod (fun i : Fin (max_exp + 1) ↦ (seq i).val) = 0 := by
        have hlt : ∑ m : 𝔪, (Classical.choose (hnilp_m m) + 1) <
            ∑ m : 𝔪, (Finset.univ.filter (fun i : Fin (max_exp + 1) ↦ seq i = m)).card := by
          have hsum_card :
              ∑ m : 𝔪, (Finset.univ.filter (fun i : Fin (max_exp + 1) ↦ seq i = m)).card =
              max_exp + 1 := by
            rw [← Finset.card_biUnion (fun a _ b _ hab ↦
              Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
                simp only [Finset.mem_filter] at hx1 hx2; exact hab (hx1.2.symm.trans hx2.2))]
            have huniv : (Finset.univ.biUnion fun m : 𝔪 ↦
                Finset.univ.filter (fun i : Fin (max_exp + 1) ↦ seq i = m)) = Finset.univ := by
              ext i; simp
            rw [huniv, Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨m₀, _, hm₀_lt⟩ := Finset.exists_lt_of_sum_lt hlt
        let k₀ := Classical.choose (hnilp_m m₀)
        have hm₀_pow : m₀.val ^ (k₀ + 1) = 0 :=
          Subtype.ext ((hpow_eq k₀ m₀.val).trans (Classical.choose_spec (hnilp_m m₀)))
        let fib := Finset.univ.filter (fun i : Fin (max_exp + 1) ↦ seq i = m₀)
        have hm₀_lt' : k₀ + 1 < fib.card := hm₀_lt
        have hfib_prod : fib.prod (fun i ↦ (seq i).val) = m₀.val ^ fib.card := by
          rw [← Finset.prod_const]
          exact Finset.prod_congr rfl fun i hi ↦ by
            simp only [fib, Finset.mem_filter] at hi; rw [hi.2]
        obtain ⟨d_ex, hd_ex⟩ : ∃ d_ex, fib.card = (k₀ + 1) + d_ex :=
          ⟨fib.card - (k₀ + 1), by omega⟩
        rw [← Finset.prod_sdiff (Finset.subset_univ fib), hfib_prod, hd_ex, pow_add, hm₀_pow]
        simp only [zero_mul, mul_zero]
      rw [hprod_zero, ZeroMemClass.coe_zero, zero_mul]
    let rm := Nat.find hex_rm
    have hrm_inf : (Ann (rm + 1) : Set R).Infinite := Nat.find_spec hex_rm
    have hrm_fin : (Ann rm : Set R).Finite := by
      cases hrm : rm with
      | zero =>
        refine (Set.finite_singleton (0 : R)).subset ?_; rintro y ⟨hyMp, hy0⟩
        have h0 := hy0 Fin.elim0
        simp only [Finset.univ_eq_empty, Finset.prod_empty, hOneF₁] at h0
        rw [(he₁_id y hyMp.1).1] at h0
        exact Set.mem_singleton_iff.mpr h0
      | succ r' => exact Set.not_infinite.mp (Nat.find_min hex_rm (by omega : r' < rm))
    have : Finite (Ann rm) := hrm_fin.to_subtype
    have hm_cent : ∀ m ∈ 𝔪, ∀ x ∈ T₁, m.val * x = x * m.val := fun m hm x hxT₁ ↦
      hF₁_nilp m.val m.property (fun _ _ ⟨w, hwF₁, hmw⟩ ↦
        (IsLocalRing.notMem_maximalIdeal.mpr
          (isUnit_iff_exists_inv.mpr ⟨⟨w, hwF₁⟩, Subtype.ext hmw⟩)) hm) x (hT₁S₀ hxT₁)
    obtain ⟨Z_F, hZF_inf, hZF_T₁, hZF_comm_F₁⟩ :=
      infinite_centralizer_of_finite_field_bimodule hNoInf F₁
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        e₁ he₁F₁ rfl T₁ he₁_id
        (Ann (rm + 1)) (Ann rm) (fun _ hy ↦ hy.1.1) hrm_inf p rfl (fun _ hy ↦ hy.1.2)
        (fun f hf y hy ↦ ⟨⟨⟨mul_mem (hF₁CT₁ hf).2 hy.1.1,
          by dsimp only; rw [← mul_smul_comm, hy.1.2, mul_zero]⟩, fun seq ↦ by
          have hcomm_seq := hcommC
            (hF₁CT₁ (Finset.univ.prod (fun i : Fin (rm +
                1) ↦ (seq i).val)).property).1 (hF₁CT₁ hf).1
          rw [← mul_assoc, hcomm_seq, mul_assoc, hy.2 seq, mul_zero]⟩,
          ⟨⟨mul_mem hy.1.1 (hF₁CT₁ hf).2,
            by dsimp only; rw [← smul_mul_assoc, hy.1.2, zero_mul]⟩,
            fun seq ↦ by rw [← mul_assoc, hy.2 seq, zero_mul]⟩⟩)
        (fun y hy z hz ↦ ⟨⟨mul_mem hy.1 hz.1, fun seq ↦ by
          have hprod_comm : ∀ s : Finset (Fin rm),
              (s.prod (fun i ↦ (seq i).val)).val * y = y * (s.prod (fun i ↦ (seq i).val)).val := by
            intro s; induction s using Finset.induction_on with
            | empty =>
              simp only [Finset.prod_empty, hOneF₁, (he₁_id y hy.1.1).1, (he₁_id y hy.1.1).2]
            | insert i s hi ih =>
              rw [Finset.prod_insert hi]
              change (seq i).val.val * (s.prod (fun j ↦ (seq j).val)).val * y =
                y * ((seq i).val.val * (s.prod (fun j ↦ (seq j).val)).val)
              rw [mul_assoc, ih, ← mul_assoc, hm_cent (seq i).val
                  (seq i).property y hy.1.1, mul_assoc]
          rw [← mul_assoc, hprod_comm Finset.univ, mul_assoc, hz.2 seq, mul_zero]⟩,
          ⟨mul_mem hz.1 hy.1, fun seq ↦ by rw [← mul_assoc, hz.2 seq, zero_mul]⟩⟩)
        (fun m hm y hy ↦ by
          suffices hL : m.val * y ∈ Ann rm from ⟨hL, hm_cent m hm y hy.1.1 ▸ hL⟩
          refine ⟨⟨mul_mem (hF₁CT₁ m.property).2 hy.1.1,
            by dsimp only; rw [← mul_smul_comm, hy.1.2, mul_zero]⟩, fun seq ↦ ?_⟩
          let seq' : Fin (rm + 1) → 𝔪 := Fin.snoc seq ⟨m, hm⟩
          have hprod' : (Finset.univ.prod (fun i : Fin (rm + 1) ↦ (seq' i).val)).val =
              (Finset.univ.prod (fun i : Fin rm ↦ (seq i).val)).val * m.val := by
            have hsnoc : Finset.univ.prod (fun i : Fin (rm + 1) ↦ (seq' i).val) =
                Finset.univ.prod (fun i : Fin rm ↦ (seq i).val) * m := by
              rw [Fin.prod_univ_castSucc]; simp [seq']
            rw [hsnoc]; rfl
          rw [← mul_assoc, ← hprod']; exact hy.2 seq') hm_cent
    have hZF_comm_C : ∀ z ∈ Z_F, ∀ c ∈ C, c * z = z * c := fun z hzZF c hcC ↦ by
      have he₁C : e₁ ∈ C := (hF₁CT₁ he₁F₁).1; have he₁_z := he₁_id z (hZF_T₁ hzZF)
      have hce₁_F₁ : c * e₁ ∈ F₁ := hF₁_sub (c * e₁) ⟨mul_mem hcC he₁C, by
        calc e * (c * e₁) = (e * c) * e₁ := (mul_assoc _ _ _).symm
          _ = (c * e) * e₁ := by rw [hcommC heC hcC]
          _ = c * (e * e₁) := mul_assoc _ _ _
          _ = c * e₁ := by rw [(hT₁T_init (hF₁CT₁ he₁F₁).2).2.1]⟩ (by
        calc e₁ * (c * e₁) = (e₁ * c) * e₁ := (mul_assoc _ _ _).symm
          _ = (c * e₁) * e₁ := by rw [hcommC he₁C hcC]
          _ = c * (e₁ * e₁) := mul_assoc _ _ _
          _ = c * e₁ := by rw [he₁_idem])
      calc c * z = c * (e₁ * z) := by rw [he₁_z.1]
        _ = (c * e₁) * z := (mul_assoc _ _ _).symm
        _ = z * (c * e₁) := hZF_comm_F₁ z hzZF (c * e₁) hce₁_F₁
        _ = (z * c) * e₁ := (mul_assoc _ _ _).symm
        _ = (z * e₁) * c := by rw [mul_assoc, hcommC hcC he₁C, ← mul_assoc]
        _ = z * c := by rw [he₁_z.2]
    let S' : NonUnitalSubring R := NonUnitalSubring.closure (Z_F ∪ (C : Set R))
    have ha₁_cent_S' : ∀ x ∈ S', a₁ * x = x * a₁ := fun x hx ↦ by
      refine NonUnitalSubring.closure_induction (fun z hz ↦ ?_) (by simp)
        (fun _ _ _ _ hu hv ↦ by rw [mul_add, add_mul, hu, hv])
        (fun _ _ hu ↦ by rw [mul_neg, neg_mul, hu])
        (fun _ _ _ _ hu hv ↦ by rw [← mul_assoc, hu, mul_assoc, hv, mul_assoc]) hx
      rcases hz with hzZF | hzC
      · exact hZF_comm_C z hzZF a₁ (hF₁CT₁ ha₁F₁).1
      · exact hcommC (hF₁CT₁ ha₁F₁).1 hzC
    obtain ⟨z, hz, hnc_z⟩ :=
      hnoStep S' (Set.subset_union_right.trans NonUnitalSubring.subset_closure)
        (NonUnitalSubring.closure_le.mpr (Set.union_subset
          (fun _ hz ↦ hS₀_le (hT₁S₀ (hZF_T₁ hz))) hCS))
        (hZF_inf.mono (Set.subset_union_left.trans NonUnitalSubring.subset_closure))
        a₁ (hF₁CT₁ ha₁F₁).1 ⟨x₁, hS₀_le hx₁S₀, ha₁_nc⟩
    exact hnc_z (ha₁_cent_S' z hz)

/-! ### 6. Main Theorems (Non-Unital and Unital Laffey Theorems) -/

/-- **Laffey's Theorem (Non-Unital Case)**: Every infinite associative (not necessarily unital)
ring $R$ contains an infinite multiplicatively commutative non-unital subring $S \le R$. -/
theorem NonUnitalRing.exists_infinite_isMulCommutative_nonUnitalSubring
    (R : Type u) [NonUnitalRing R] [Infinite R] :
    ∃ S : NonUnitalSubring R, Infinite S ∧ IsMulCommutative S := by
  classical
  by_contra hNoInf_raw; push Not at hNoInf_raw
  have hNoInf : ∀ S : NonUnitalSubring R, IsMulCommutative S → Finite S :=
    fun S hcomm ↦ Set.not_infinite.mp fun hinf ↦ hNoInf_raw S hinf.to_subtype hcomm
  obtain ⟨C, hCcomm, hCmax⟩ := exists_maximal_isMulCommutative (R := R)
  have : Finite C := hNoInf C hCcomm; have : Fintype C := Fintype.ofFinite C
  let GoodSub := {S : NonUnitalSubring R // C ≤ S ∧ (S : Set R).Infinite}
  let hex_step (st : GoodSub) :=
    exists_strictly_larger_centralIn hNoInf hCcomm hCmax st.property.1 st.property.2
  let step : GoodSub → GoodSub := fun st ↦
    ⟨Classical.choose (hex_step st), (Classical.choose_spec (hex_step st)).1,
      (Classical.choose_spec (hex_step st)).2.2.1⟩
  let seq : ℕ → GoodSub := Nat.rec ⟨⊤, le_top, Set.infinite_univ⟩ (fun _ st ↦ step st)
  let centralSet (S : NonUnitalSubring R) : Finset C :=
    Finset.univ.filter (fun c : C ↦ ∀ x ∈ S, c.val * x = x * c.val)
  have hcard_lt : ∀ n : ℕ, (centralSet (seq n).val).card < (centralSet (seq (n + 1)).val).card := by
    intro n
    have hspec := Classical.choose_spec (hex_step (seq n))
    obtain ⟨c, hcC, ⟨x, hxS, hnc_x⟩, hcent⟩ := hspec.2.2.2
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro z hz; rw [Finset.mem_filter] at hz ⊢
      exact ⟨Finset.mem_univ z, fun y hy ↦ hz.2 y (hspec.2.1 hy)⟩
    · intro heq; have hmem1 : ⟨c, hcC⟩ ∈ centralSet (seq (n + 1)).val :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcent⟩
      rw [← heq, Finset.mem_filter] at hmem1; exact hnc_x (hmem1.2 x hxS)
  have hcard_ge : ∀ n : ℕ, n ≤ (centralSet (seq n).val).card := fun n ↦ by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ihn => exact Nat.succ_le_of_lt (lt_of_le_of_lt ihn (hcard_lt n))
  have hbound : Fintype.card C + 1 ≤ Fintype.card C :=
    le_trans (hcard_ge (Fintype.card C + 1)) (Finset.card_le_univ _)
  omega

/-- **Laffey's Theorem (Unital Case)**: Every infinite associative unital ring $R$ contains an
infinite multiplicatively commutative unital subring $S \le R$. -/
theorem Ring.exists_infinite_isMulCommutative_subring
    (R : Type u) [Ring R] [Infinite R] :
    ∃ S : Subring R, Infinite S ∧ IsMulCommutative S := by
  obtain ⟨S, hSinf, hScomm⟩ := NonUnitalRing.exists_infinite_isMulCommutative_nonUnitalSubring R
  refine ⟨Subring.closure (S : Set R), ?_, Subring.isMulCommutative_closure fun x hx y hy _ ↦ ?_⟩
  · exact (Set.infinite_coe_iff.mp hSinf |>.mono Subring.subset_closure).to_subtype
  · exact congrArg Subtype.val (hScomm.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)

end Laffey
end
