module

public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Defs
public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Morphisms
public import PaperLib.Algebra.Hyperstructure.KrasnerHyperring
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Basic.SetLike.Basic

import PaperLib.Algebra.Hyperstructure.KrasnerQuotient
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.OfFn

/-!
# Krasner $(m, n)$-Hyperrings: Subhyperrings, Direct Products, and Binary Embeddings

Building on `PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Defs` and
`PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Morphisms`, this module develops:

1. **Subhyperrings (`MNSubhyperring`)**: `SetLike` and `PartialOrder`, closure under `haddTwo`,
   `mulTwo`, and `mpow`, induced `CommKrasnerMNHyperring S m n` on `↥S`, injective embedding
   `MNSubhyperring.subtype`, `⊤`, `⊓`, `comap`, and `MNHyperringHom.range`.
2. **Direct products (`Prod` and `Pi`)**: binary direct product `A₁ × A₂` and indexed direct
   product `∀ j, A j`, coordinate projections (`fst`, `snd`, `eval`), and pairing/tupling
   (`prod`, `pi`).
3. **Binary-to-`(2, n)` Krasner hyperring bridge**: `CommKrasnerHyperring.toCommKrasnerMNHyperring`
   lifting any binary commutative Krasner hyperring `R` to a commutative Krasner
   $(2, n)$-hyperring for all $n \ge 2$, functorial lifts of `KrasnerHom` and `KrasnerEquiv`,
   and multivalued $(2, n)$-hyperring witnesses.

## Main declarations

- `MNSubhyperring`, `MNSubhyperring.instCommKrasnerMNHyperring`, `MNSubhyperring.subtype`,
  `MNSubhyperring.subtype_injective`, `MNSubhyperring.comap`, `MNHyperringHom.range`.
- `instCommKrasnerMNHyperringProd`, `MNHyperringHom.fst`, `MNHyperringHom.snd`,
  `MNHyperringInclHom.prod`, `MNHyperringHom.prod`, `commKrasnerMNHyperringPi`,
  `instCommKrasnerMNHyperringPi`, `MNHyperringHom.eval`, `MNHyperringInclHom.pi`,
  `MNHyperringHom.pi`, `DiscreteMN.hadd_subsingleton`.
- `CommKrasnerHyperring.toCommKrasnerMNHyperring`, `KrasnerHom.toMNHyperringHom`,
  `KrasnerEquiv.toMNHyperringEquiv`, `exists_multivalued_commKrasnerTwoNHyperring`.

## References

* Mahdi Anbarloei, *On weakly S-primary hyyperideals*, arXiv:2408.01758 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

/-! ### Section 1: Subhyperrings (`MNSubhyperring`) -/

/-- A unital subhyperring of a commutative Krasner `(m, n)`-hyperring `A`. -/
@[ext] structure MNSubhyperring (A : Type*) {m n : ℕ} [CommKrasnerMNHyperring A m n] where
  /-- Underlying subset of elements of `A`. -/
  carrier : Set A
  /-- Membership of the multiplicative identity `1`. -/
  one_mem' : (1 : A) ∈ carrier
  /-- Membership of the scalar additive identity `0`. -/
  zero_mem' : (0 : A) ∈ carrier
  /-- Setwise closure under `m`-ary hyperaddition. -/
  hadd_mem' : ∀ v : Fin m → A, (∀ i, v i ∈ carrier) → NAryHyperAdd.hadd v ⊆ carrier
  /-- Closure under unary negation. -/
  neg_mem' : ∀ {x : A}, x ∈ carrier → -x ∈ carrier
  /-- Closure under `n`-ary multiplication. -/
  hmul_mem' : ∀ v : Fin n → A, (∀ i, v i ∈ carrier) →
    CommKrasnerMNHyperring.hmul v ∈ carrier

namespace MNSubhyperring
section Basic
variable {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
  {S S₁ S₂ : MNSubhyperring A} {x y : A}

/-- `SetLike` instance for `MNSubhyperring A`. -/
instance instSetLike : SetLike (MNSubhyperring A) A where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr

/-- `PartialOrder` instance on `MNSubhyperring A` induced by subset inclusion. -/
instance instPartialOrder : PartialOrder (MNSubhyperring A) := PartialOrder.ofSetLike _

/-- Membership in `S.carrier` as membership in `S`. -/
@[simp, grind =] theorem mem_carrier : x ∈ S.carrier ↔ x ∈ S := Iff.rfl

/-- `1` belongs to every subhyperring `S`. -/
@[simp] theorem one_mem (S : MNSubhyperring A) : (1 : A) ∈ S := S.one_mem'

/-- `0` belongs to every subhyperring `S`. -/
@[simp] theorem zero_mem (S : MNSubhyperring A) : (0 : A) ∈ S := S.zero_mem'

/-- Closure of `S` under `m`-ary hyperaddition. -/
theorem hadd_mem (S : MNSubhyperring A) {v : Fin m → A} (hv : ∀ i, v i ∈ S) :
    NAryHyperAdd.hadd v ⊆ (S : Set A) := S.hadd_mem' v hv

/-- Closure of `S` under unary negation. -/
theorem neg_mem (S : MNSubhyperring A) (hx : x ∈ S) : -x ∈ S := S.neg_mem' hx

/-- Negation invariance of membership in `S`. -/
@[simp, grind =] theorem neg_mem_iff : -x ∈ S ↔ x ∈ S :=
  ⟨fun h ↦ CanonicalNAryHypergroup.neg_neg x ▸ S.neg_mem h, S.neg_mem⟩

/-- Closure of `S` under `n`-ary multiplication. -/
theorem hmul_mem (S : MNSubhyperring A) {v : Fin n → A} (hv : ∀ i, v i ∈ S) :
    CommKrasnerMNHyperring.hmul v ∈ S := S.hmul_mem' v hv

/-- Closure of `S` under derived binary hyperaddition `haddTwo`. -/
theorem haddTwo_mem (S : MNSubhyperring A) (hx : x ∈ S) (hy : y ∈ S) :
    CanonicalNAryHypergroup.haddTwo x y ⊆ (S : Set A) := by
  rw [CanonicalNAryHypergroup.haddTwo_def]
  refine S.hadd_mem fun i ↦ ?_
  rw [NAry.twoSlot_apply]; split_ifs <;> simp [hx, hy, S.zero_mem]

/-- Closure of `S` under derived binary multiplication `mulTwo`. -/
theorem mulTwo_mem (S : MNSubhyperring A) (hx : x ∈ S) (hy : y ∈ S) :
    CommKrasnerMNHyperring.mulTwo x y ∈ S := by
  rw [CommKrasnerMNHyperring.mulTwo_def]
  refine S.hmul_mem fun i ↦ ?_
  rw [NAry.twoSlot_apply]; split_ifs <;> simp [hx, hy, S.one_mem]

/-- Closure of `S` under derived natural powers `mpow`. -/
theorem mpow_mem (S : MNSubhyperring A) (hx : x ∈ S) (k : ℕ) :
    CommKrasnerMNHyperring.mpow x k ∈ S := by
  induction k with
  | zero => simp [S.one_mem]
  | succ k ih => rw [CommKrasnerMNHyperring.mpow_succ]; exact S.mulTwo_mem ih hx

/-- Scalar additive identity `0` on `↥S`. -/
instance instZeroSubtype (S : MNSubhyperring A) : Zero S := ⟨⟨0, S.zero_mem⟩⟩

/-- Multiplicative identity `1` on `↥S`. -/
instance instOneSubtype (S : MNSubhyperring A) : One S := ⟨⟨1, S.one_mem⟩⟩

/-- Unary negation on `↥S`. -/
instance instNegSubtype (S : MNSubhyperring A) : Neg S := ⟨fun x ↦ ⟨-x.val, S.neg_mem x.property⟩⟩

/-- Induced `m`-ary hyperaddition on `↥S`. -/
instance instNAryHyperAddSubtype (S : MNSubhyperring A) : NAryHyperAdd S m where
  hadd v := {z : S | (z : A) ∈ NAryHyperAdd.hadd (fun i ↦ (v i : A))}

/-- Coercion of `(0 : S)` to `A`. -/
@[simp] theorem coe_zero (S : MNSubhyperring A) : ((0 : S) : A) = 0 := rfl

/-- Coercion of `(1 : S)` to `A`. -/
@[simp] theorem coe_one (S : MNSubhyperring A) : ((1 : S) : A) = 1 := rfl

/-- Coercion of `(-x : S)` to `A`. -/
@[simp] theorem coe_neg (S : MNSubhyperring A) (x : S) : ((-x : S) : A) = -x.val := rfl

/-- Membership characterization for `m`-ary hyperaddition on `↥S`. -/
@[simp, grind =] theorem mem_hadd_subtype_iff {S : MNSubhyperring A} {v : Fin m → S} {z : S} :
    z ∈ NAryHyperAdd.hadd v ↔ (z : A) ∈ NAryHyperAdd.hadd (fun i ↦ (v i : A)) := Iff.rfl

private lemma coe_oneSlot_eq (S : MNSubhyperring A) {k : ℕ} (x y : S) :
    (fun i : Fin k ↦ ((NAry.oneSlot k x y i : S) : A)) = NAry.oneSlot k (x : A) (y : A) := by
  ext i; simp only [NAry.oneSlot_apply]; split_ifs <;> rfl

private lemma coe_twoSlot_eq (S : MNSubhyperring A) {k : ℕ} (x y z : S) :
    (fun i : Fin k ↦ ((NAry.twoSlot k x y z i : S) : A)) =
      NAry.twoSlot k (x : A) (y : A) (z : A) := by
  ext i; simp only [NAry.twoSlot_apply]; split_ifs <;> rfl

private lemma coe_ite_eq (S : MNSubhyperring A) (c₁ c₂ : Prop) [Decidable c₁] [Decidable c₂]
    (x y z : S) :
    ((if c₁ then x else if c₂ then y else z : S) : A) =
      if c₁ then (x : A) else if c₂ then (y : A) else (z : A) := by split_ifs <;> rfl

private lemma zero_unique_of_hadd_zero_self (hm : 2 ≤ m) {e : A}
    (h0e : NAryHyperAdd.hadd (NAry.oneSlot m (0 : A) e) = {0}) : e = 0 := by
  refine CanonicalNAryHypergroup.zero_unique e fun x ↦ ?_
  let v : Fin (2 * m - 1) → A := fun t ↦ if t.val = 0 then x else if t.val < m then e else 0
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hassoc := CanonicalNAryHypergroup.hadd_assoc i₀ i₁ (by simp [i₀, i₁]) v
  have hslice0 : NAry.hyperopAssocSlice i₀ NAryHyperAdd.hadd v =
      NAryHyperAdd.hadd (NAry.oneSlot m x e) := by
    rw [NAry.hyperopAssocSlice_def]
    have hinner : (fun k : Fin m ↦ v ⟨i₀.val + k.val, by omega⟩) = NAry.oneSlot m x e := by
      ext k; simp only [i₀, Nat.zero_add, v, NAry.oneSlot_apply]; split_ifs with hk0 hkm
      · rfl
      · rfl
      · exact absurd k.isLt hkm
    have houter : ∀ y : A, (fun k : Fin m ↦
        if k.val < i₀.val then v ⟨k.val, by omega⟩
        else if k.val = i₀.val then y
        else v ⟨k.val + m - 1, by omega⟩) = NAry.oneSlot m y 0 := by
      intro y; ext k; dsimp only [i₀]; split_ifs with hlt heq
      · omega
      · simp [NAry.oneSlot_apply, heq]
      · have hge : ¬ (k.val + m - 1 < m) := by omega
        have hne0 : k.val + m - 1 ≠ 0 := by omega
        simp [NAry.oneSlot_apply, v, hne0, hge, heq]
    rw [hinner]; simp_rw [houter, CanonicalNAryHypergroup.hadd_zero]; ext w; simp
  have hslice1 : NAry.hyperopAssocSlice i₁ NAryHyperAdd.hadd v = {x} := by
    rw [NAry.hyperopAssocSlice_def]
    have hinner : NAryHyperAdd.hadd (fun k : Fin m ↦ v ⟨i₁.val + k.val, by omega⟩) = {0} := by
      let im1 : Fin m := ⟨m - 1, by omega⟩
      let τ : Equiv.Perm (Fin m) := Equiv.swap i₀ im1
      have hcomp : NAry.oneSlot m (0 : A) e ∘ τ =
          fun k : Fin m ↦ v ⟨i₁.val + k.val, by omega⟩ := by
        ext k; rcases eq_or_ne k im1 with rfl | hk
        · have hτ : τ im1 = i₀ := Equiv.swap_apply_right i₀ im1
          have hm_lt : m < 2 * m - 1 := by omega
          have hidx : (⟨i₁.val + im1.val, by omega⟩ : Fin (2 * m - 1)) = ⟨m, hm_lt⟩ :=
            Fin.ext (by dsimp only [i₁, im1]; omega)
          rw [Function.comp_apply, hτ, hidx, NAry.oneSlot_apply]
          have hm0 : m ≠ 0 := by omega
          simp [i₀, v, hm0]
        · have hk_lt : k.val < m - 1 := by
            have hlt := k.isLt; have hne : k.val ≠ m - 1 := fun h ↦ hk (Fin.ext (by simp [im1, h]))
            omega
          have hτ : τ k ≠ i₀ := fun h ↦
            hk (τ.injective (h.trans (Equiv.swap_apply_right i₀ im1).symm))
          have hτ0 : (τ k).val ≠ 0 := fun h ↦ hτ (Fin.ext h)
          have h1km : i₁.val + k.val < m := by dsimp only [i₁]; omega
          rw [Function.comp_apply, NAry.oneSlot_apply]
          simp [hτ0, v, h1km]
      rw [← hcomp, CanonicalNAryHypergroup.hadd_comm τ (NAry.oneSlot m (0 : A) e), h0e]
    rw [hinner]; simp only [Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left]
    have houter : (fun k : Fin m ↦
        if k.val < i₁.val then v ⟨k.val, by omega⟩
        else if k.val = i₁.val then (0 : A)
        else v ⟨k.val + m - 1, by omega⟩) = NAry.oneSlot m x 0 := by
      ext k; dsimp only [i₁]; split_ifs with hlt heq
      · have hk0 : k.val = 0 := by omega
        simp [NAry.oneSlot_apply, v, hk0]
      · have hk0 : k.val ≠ 0 := by omega
        simp [NAry.oneSlot_apply, hk0]
      · have hk0 : k.val ≠ 0 := by omega
        have hne0 : k.val + m - 1 ≠ 0 := by omega
        have hge : ¬ (k.val + m - 1 < m) := by omega
        simp [NAry.oneSlot_apply, v, hne0, hge, hk0]
    rw [houter, CanonicalNAryHypergroup.hadd_zero]
  rw [← hslice0, ← hslice1, hassoc]

/-- Induced `CommKrasnerMNHyperring S m n` structure on any subhyperring `S : MNSubhyperring A`. -/
instance instCommKrasnerMNHyperring (S : MNSubhyperring A) : CommKrasnerMNHyperring S m n where
  two_le_add := CanonicalNAryHypergroup.two_le_add A
  hadd_nonempty v :=
    let ⟨w, hw⟩ := CanonicalNAryHypergroup.hadd_nonempty (fun i ↦ (v i : A))
    ⟨⟨w, S.hadd_mem (fun i ↦ (v i).property) hw⟩, hw⟩
  hadd_assoc i j hij v := by
    ext z; simp only [NAry.mem_hyperopAssocSlice_iff, mem_hadd_subtype_iff]
    have hslice : ∀ idx : Fin m,
        (∃ y : S,
          (y : A) ∈ NAryHyperAdd.hadd (fun k : Fin m ↦ (v ⟨idx.val + k.val, by omega⟩ : A)) ∧
          (z : A) ∈ NAryHyperAdd.hadd (fun k : Fin m ↦
            ((if k.val < idx.val then v ⟨k.val, by omega⟩
              else if k.val = idx.val then y
              else v ⟨k.val + m - 1, by omega⟩ : S) : A))) ↔
        (z : A) ∈ NAry.hyperopAssocSlice idx NAryHyperAdd.hadd (fun t ↦ (v t : A)) := by
      intro idx; simp only [NAry.mem_hyperopAssocSlice_iff, S.coe_ite_eq]
      exact ⟨fun ⟨y, hy1, hy2⟩ ↦ ⟨y.val, hy1, hy2⟩, fun ⟨y, hy1, hy2⟩ ↦
        ⟨⟨y, S.hadd_mem (fun k ↦ (v ⟨idx.val + k.val, by omega⟩).property) hy1⟩, hy1, hy2⟩⟩
    rw [hslice i, hslice j, CanonicalNAryHypergroup.hadd_assoc i j hij (fun t ↦ (v t : A))]
  hadd_comm σ v := by
    ext z; simp only [mem_hadd_subtype_iff]
    exact CanonicalNAryHypergroup.hadd_comm σ (fun i ↦ (v i : A)) ▸ Iff.rfl
  hadd_zero x := by
    ext z; simp only [mem_hadd_subtype_iff, S.coe_oneSlot_eq, coe_zero,
      CanonicalNAryHypergroup.hadd_zero, Set.mem_singleton_iff, Subtype.ext_iff]
  zero_unique e he := by
    have h0e_S := he 0
    have h0e : NAryHyperAdd.hadd (NAry.oneSlot m (0 : A) (e : A)) = {0} := by
      ext w; simp only [Set.mem_singleton_iff]
      refine ⟨fun hw ↦ ?_, ?_⟩
      · have hwS : w ∈ S := S.hadd_mem (fun i ↦ by
          rw [NAry.oneSlot_apply]; split_ifs
          · exact S.zero_mem
          · exact e.property) hw
        have hmem : (⟨w, hwS⟩ : S) ∈ NAryHyperAdd.hadd (NAry.oneSlot m (0 : S) e) := by
          rw [mem_hadd_subtype_iff, S.coe_oneSlot_eq]; exact hw
        rw [h0e_S, Set.mem_singleton_iff] at hmem; exact congrArg Subtype.val hmem
      · rintro rfl
        have hmem : (0 : S) ∈ NAryHyperAdd.hadd (NAry.oneSlot m (0 : S) e) := by
          rw [h0e_S]; rfl
        rw [mem_hadd_subtype_iff, S.coe_oneSlot_eq] at hmem; exact hmem
    exact Subtype.ext (zero_unique_of_hadd_zero_self (CanonicalNAryHypergroup.two_le_add A) h0e)
  zero_mem_hadd_neg x := by
    rw [mem_hadd_subtype_iff, S.coe_twoSlot_eq, coe_neg, coe_zero]
    exact CanonicalNAryHypergroup.zero_mem_hadd_neg (x : A)
  neg_unique x y h := by
    rw [mem_hadd_subtype_iff, S.coe_twoSlot_eq, coe_zero] at h
    exact Subtype.ext (CanonicalNAryHypergroup.neg_unique (x : A) (y : A) h)
  hadd_rev {x} {v} hx i := by
    rw [mem_hadd_subtype_iff] at hx ⊢
    have hcomp : (fun j : Fin m ↦ (Function.update (fun j ↦ -v j) i x j : A)) =
        Function.update (fun j ↦ -(v j : A)) i (x : A) := by
      ext j; rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [hj]
    rw [hcomp]; exact CanonicalNAryHypergroup.hadd_rev hx i
  two_le_mul := CommKrasnerMNHyperring.two_le_mul A
  hmul v := ⟨CommKrasnerMNHyperring.hmul (fun i ↦ (v i : A)), S.hmul_mem (fun i ↦ (v i).property)⟩
  hmul_assoc i j hij v := by
    apply Subtype.ext; simp only [NAry.opAssocSlice_def, S.coe_ite_eq]
    exact CommKrasnerMNHyperring.hmul_assoc i j hij (fun t ↦ (v t : A))
  hmul_comm σ v := Subtype.ext (CommKrasnerMNHyperring.hmul_comm σ (fun i ↦ (v i : A)))
  hmul_one x := by
    apply Subtype.ext; let u : Fin n → S := NAry.oneSlot n x 1
    change CommKrasnerMNHyperring.hmul (fun i : Fin n ↦ (u i : A)) = (x : A)
    rw [S.coe_oneSlot_eq, coe_one, CommKrasnerMNHyperring.hmul_one]
  hmul_zero v := fun ⟨i, hi⟩ ↦ Subtype.ext
    (CommKrasnerMNHyperring.hmul_zero (fun j ↦ (v j : A)) ⟨i, congrArg Subtype.val hi⟩)
  hmul_hadd i a x := by
    ext w; simp only [Set.mem_image, mem_hadd_subtype_iff]
    have hdist := CommKrasnerMNHyperring.hmul_hadd i (fun j ↦ (a j : A)) (fun k ↦ (x k : A))
    have hmap : ∀ u : S,
        CommKrasnerMNHyperring.hmul (fun j ↦ (Function.update a i u j : A)) =
          CommKrasnerMNHyperring.hmul (Function.update (fun j ↦ (a j : A)) i (u : A)) := by
      intro u; congr 1; ext j; rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [hj]
    have hrhs : (fun k : Fin m ↦
        CommKrasnerMNHyperring.hmul (Function.update (fun j ↦ (a j : A)) i (x k : A))) =
        (fun k : Fin m ↦
          CommKrasnerMNHyperring.hmul (fun j ↦ (Function.update a i (x k) j : A))) := by
      ext k; exact (hmap (x k)).symm
    rw [hrhs] at hdist
    constructor
    · rintro ⟨u, hu, rfl⟩; rw [← hdist, Set.mem_image]; exact ⟨u.val, hu, (hmap u).symm⟩
    · intro hw; rw [← hdist, Set.mem_image] at hw; rcases hw with ⟨u, hu, huw⟩
      have huS : u ∈ S := S.hadd_mem (fun k ↦ (x k).property) hu
      refine ⟨⟨u, huS⟩, hu, Subtype.ext ?_⟩
      change CommKrasnerMNHyperring.hmul (fun j ↦ (Function.update a i ⟨u, huS⟩ j : A)) = w.val
      rw [hmap ⟨u, huS⟩]; exact huw

/-- Coercion of `hmul` on `↥S` to `A`. -/
@[simp] theorem coe_hmul (S : MNSubhyperring A) (v : Fin n → S) :
    ((CommKrasnerMNHyperring.hmul v : S) : A) =
      CommKrasnerMNHyperring.hmul (fun i ↦ (v i : A)) := rfl

/-- Canonical injective homomorphism `↥S → A` from a subhyperring `S`. -/
def subtype (S : MNSubhyperring A) : MNHyperringHom S A where
  toFun := Subtype.val
  map_zero' := rfl
  map_one' := rfl
  map_hadd' v := by
    ext y; simp only [Set.mem_image, mem_hadd_subtype_iff]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ hz,
      fun hy ↦ ⟨⟨y, S.hadd_mem (fun i ↦ (v i).property) hy⟩, hy, rfl⟩⟩
  map_hmul' _ := rfl

/-- Evaluation of `MNSubhyperring.subtype`. -/
@[simp, grind =] theorem subtype_apply (S : MNSubhyperring A) (x : S) :
    S.subtype x = (x : A) := rfl

/-- Injectivity of `MNSubhyperring.subtype`. -/
theorem subtype_injective (S : MNSubhyperring A) : Function.Injective S.subtype :=
  Subtype.coe_injective

/-- Top subhyperring `⊤` containing all elements of `A`. -/
instance instTop : Top (MNSubhyperring A) :=
  ⟨⟨Set.univ, trivial, trivial, fun _ _ _ _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩

/-- Carrier of `⊤ : MNSubhyperring A`. -/
@[simp] theorem coe_top : ((⊤ : MNSubhyperring A) : Set A) = Set.univ := rfl

/-- Every element belongs to `⊤ : MNSubhyperring A`. -/
@[simp] theorem mem_top (x : A) : x ∈ (⊤ : MNSubhyperring A) := trivial

/-- Binary intersection `S₁ ⊓ S₂` of subhyperrings. -/
instance instMin : Min (MNSubhyperring A) where
  min S₁ S₂ :=
    { carrier := (S₁ : Set A) ∩ S₂
      one_mem' := ⟨S₁.one_mem, S₂.one_mem⟩
      zero_mem' := ⟨S₁.zero_mem, S₂.zero_mem⟩
      hadd_mem' := fun _ hv _ hz ↦
        ⟨S₁.hadd_mem (fun i ↦ (hv i).1) hz, S₂.hadd_mem (fun i ↦ (hv i).2) hz⟩
      neg_mem' := fun hx ↦ ⟨S₁.neg_mem hx.1, S₂.neg_mem hx.2⟩
      hmul_mem' := fun _ hv ↦
        ⟨S₁.hmul_mem (fun i ↦ (hv i).1), S₂.hmul_mem (fun i ↦ (hv i).2)⟩ }

/-- Carrier of `S₁ ⊓ S₂`. -/
@[simp] theorem coe_inf (S₁ S₂ : MNSubhyperring A) :
    ((S₁ ⊓ S₂ : MNSubhyperring A) : Set A) = (S₁ : Set A) ∩ S₂ := rfl

/-- Membership characterization for `S₁ ⊓ S₂`. -/
@[simp, grind =] theorem mem_inf : x ∈ S₁ ⊓ S₂ ↔ x ∈ S₁ ∧ x ∈ S₂ := Iff.rfl

/-- Preimage of a subhyperring under a strong homomorphism. -/
def comap {B : Type*} [CommKrasnerMNHyperring B m n] (f : MNHyperringHom A B)
    (S : MNSubhyperring B) : MNSubhyperring A where
  carrier := f ⁻¹' S
  one_mem' := by simp [S.one_mem]
  zero_mem' := by simp [S.zero_mem]
  hadd_mem' v hv z hz := by
    change f z ∈ S; refine S.hadd_mem (fun i ↦ hv i) ?_
    change f z ∈ NAryHyperAdd.hadd (f ∘ v); rw [← f.map_hadd]; exact ⟨z, hz, rfl⟩
  neg_mem' hx := by simp [S.neg_mem hx]
  hmul_mem' v hv := by
    change f (CommKrasnerMNHyperring.hmul v) ∈ S; rw [f.map_hmul]; exact S.hmul_mem (fun i ↦ hv i)

/-- Membership characterization for `S.comap f`. -/
@[simp, grind =] theorem mem_comap {B : Type*} [CommKrasnerMNHyperring B m n]
    (f : MNHyperringHom A B) (S : MNSubhyperring B) (x : A) :
    x ∈ S.comap f ↔ f x ∈ S := Iff.rfl

end Basic
end MNSubhyperring

/-- Image subhyperring `f.range` of a strong homomorphism `f : MNHyperringHom A B`. -/
def MNHyperringHom.range {A B : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A m n] [CommKrasnerMNHyperring B m n]
    (f : MNHyperringHom A B) : MNSubhyperring B where
  carrier := Set.range f
  one_mem' := ⟨1, f.map_one⟩
  zero_mem' := ⟨0, f.map_zero⟩
  hadd_mem' _ hv _ hw := by
    choose u hu using hv
    rw [← (funext hu : f ∘ u = _), ← f.map_hadd] at hw
    rcases hw with ⟨z, -, rfl⟩; exact ⟨z, rfl⟩
  neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, f.map_neg x⟩
  hmul_mem' _ hv := by
    choose u hu using hv
    rw [← (funext hu : f ∘ u = _), ← f.map_hmul]
    exact ⟨CommKrasnerMNHyperring.hmul u, rfl⟩

/-- Carrier of `f.range`. -/
@[simp] theorem MNHyperringHom.coe_range {A B : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A m n] [CommKrasnerMNHyperring B m n]
    (f : MNHyperringHom A B) : (f.range : Set B) = Set.range f := rfl

/-- Membership characterization for `f.range`. -/
@[simp, grind =] theorem MNHyperringHom.mem_range {A B : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A m n] [CommKrasnerMNHyperring B m n]
    (f : MNHyperringHom A B) (y : B) : y ∈ f.range ↔ ∃ x : A, f x = y := Iff.rfl

/-! ### Section 2: Direct Products (`Prod` and `Pi`) -/

section Product

private lemma prod_ite_fst {A₁ A₂ : Type*} (c₁ c₂ : Prop) [Decidable c₁] [Decidable c₂]
    (x y z : A₁ × A₂) :
    (if c₁ then x else if c₂ then y else z).1 =
      if c₁ then x.1 else if c₂ then y.1 else z.1 := by split_ifs <;> rfl

private lemma prod_ite_snd {A₁ A₂ : Type*} (c₁ c₂ : Prop) [Decidable c₁] [Decidable c₂]
    (x y z : A₁ × A₂) :
    (if c₁ then x else if c₂ then y else z).2 =
      if c₁ then x.2 else if c₂ then y.2 else z.2 := by split_ifs <;> rfl

private lemma prod_oneSlot_fst {A₁ A₂ : Type*} (k : ℕ) (x y : A₁ × A₂) :
    (fun i : Fin k ↦ (NAry.oneSlot k x y i).1) = NAry.oneSlot k x.1 y.1 := by
  ext i; simp only [NAry.oneSlot_apply]; split_ifs <;> rfl

private lemma prod_oneSlot_snd {A₁ A₂ : Type*} (k : ℕ) (x y : A₁ × A₂) :
    (fun i : Fin k ↦ (NAry.oneSlot k x y i).2) = NAry.oneSlot k x.2 y.2 := by
  ext i; simp only [NAry.oneSlot_apply]; split_ifs <;> rfl

private lemma prod_twoSlot_fst {A₁ A₂ : Type*} (k : ℕ) (x y z : A₁ × A₂) :
    (fun i : Fin k ↦ (NAry.twoSlot k x y z i).1) = NAry.twoSlot k x.1 y.1 z.1 := by
  ext i; simp only [NAry.twoSlot_apply]; split_ifs <;> rfl

private lemma prod_twoSlot_snd {A₁ A₂ : Type*} (k : ℕ) (x y z : A₁ × A₂) :
    (fun i : Fin k ↦ (NAry.twoSlot k x y z i).2) = NAry.twoSlot k x.2 y.2 z.2 := by
  ext i; simp only [NAry.twoSlot_apply]; split_ifs <;> rfl

private lemma prod_update_fst {A₁ A₂ : Type*} {k : ℕ} (v : Fin k → A₁ × A₂) (i : Fin k)
    (x : A₁ × A₂) :
    (fun j : Fin k ↦ (Function.update v i x j).1) =
      Function.update (fun j ↦ (v j).1) i x.1 := by
  ext j; rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]

private lemma prod_update_snd {A₁ A₂ : Type*} {k : ℕ} (v : Fin k → A₁ × A₂) (i : Fin k)
    (x : A₁ × A₂) :
    (fun j : Fin k ↦ (Function.update v i x j).2) =
      Function.update (fun j ↦ (v j).2) i x.2 := by
  ext j; rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]

private lemma prod_zero_unique_fst {A₁ A₂ : Type*} {m : ℕ}
    [CanonicalNAryHypergroup A₁ m] [CanonicalNAryHypergroup A₂ m] (e : A₁ × A₂)
    (he : ∀ x : A₁ × A₂, {p : A₁ × A₂ |
      p.1 ∈ NAryHyperAdd.hadd (fun i ↦ (NAry.oneSlot m x e i).1) ∧
      p.2 ∈ NAryHyperAdd.hadd (fun i ↦ (NAry.oneSlot m x e i).2)} = {x}) :
    e.1 = 0 := by
  refine CanonicalNAryHypergroup.zero_unique e.1 fun x₁ ↦ ?_
  have h := he (x₁, 0); ext y₁; simp only [Set.mem_singleton_iff]
  constructor
  · intro hy₁
    obtain ⟨y₂, hy₂⟩ := CanonicalNAryHypergroup.hadd_nonempty
      (fun i : Fin m ↦ (NAry.oneSlot m (x₁, (0 : A₂)) e i).2)
    have hmem : (y₁, y₂) ∈ ({p : A₁ × A₂ |
        p.1 ∈ NAryHyperAdd.hadd (fun i ↦ (NAry.oneSlot m (x₁, (0 : A₂)) e i).1) ∧
        p.2 ∈ NAryHyperAdd.hadd (fun i ↦ (NAry.oneSlot m (x₁, (0 : A₂)) e i).2)}) :=
      ⟨prod_oneSlot_fst m (x₁, (0 : A₂)) e ▸ hy₁, hy₂⟩
    rw [h, Set.mem_singleton_iff, Prod.ext_iff] at hmem; exact hmem.1
  · rintro rfl
    have hmem : (y₁, (0 : A₂)) ∈ ({p : A₁ × A₂ |
        p.1 ∈ NAryHyperAdd.hadd (fun i ↦ (NAry.oneSlot m (y₁, (0 : A₂)) e i).1) ∧
        p.2 ∈ NAryHyperAdd.hadd (fun i ↦ (NAry.oneSlot m (y₁, (0 : A₂)) e i).2)}) := by
      rw [h]; rfl
    exact prod_oneSlot_fst m (y₁, (0 : A₂)) e ▸ hmem.1

/-- Binary direct product `A₁ × A₂` of two commutative Krasner `(m, n)`-hyperrings. -/
instance instCommKrasnerMNHyperringProd {A₁ A₂ : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n] :
    CommKrasnerMNHyperring (A₁ × A₂) m n where
  toZero := Prod.instZero
  toOne := Prod.instOne
  toNeg := Prod.instNeg
  hadd v := {p | p.1 ∈ NAryHyperAdd.hadd (fun i ↦ (v i).1) ∧
    p.2 ∈ NAryHyperAdd.hadd (fun i ↦ (v i).2)}
  two_le_add := CanonicalNAryHypergroup.two_le_add A₁
  hadd_nonempty v :=
    let ⟨y₁, hy₁⟩ := CanonicalNAryHypergroup.hadd_nonempty (fun i ↦ (v i).1)
    let ⟨y₂, hy₂⟩ := CanonicalNAryHypergroup.hadd_nonempty (fun i ↦ (v i).2)
    ⟨(y₁, y₂), hy₁, hy₂⟩
  hadd_assoc i j hij v := by
    ext z; simp only [NAry.mem_hyperopAssocSlice_iff, Set.mem_ofPred_eq, prod_ite_fst, prod_ite_snd]
    have hslice : ∀ idx : Fin m,
        (∃ y : A₁ × A₂,
          (y.1 ∈ NAryHyperAdd.hadd (fun k : Fin m ↦ (v ⟨idx.val + k.val, by omega⟩).1) ∧
           y.2 ∈ NAryHyperAdd.hadd (fun k : Fin m ↦ (v ⟨idx.val + k.val, by omega⟩).2)) ∧
          (z.1 ∈ NAryHyperAdd.hadd (fun k : Fin m ↦
            if k.val < idx.val then (v ⟨k.val, by omega⟩).1
            else if k.val = idx.val then y.1
            else (v ⟨k.val + m - 1, by omega⟩).1) ∧
           z.2 ∈ NAryHyperAdd.hadd (fun k : Fin m ↦
            if k.val < idx.val then (v ⟨k.val, by omega⟩).2
            else if k.val = idx.val then y.2
            else (v ⟨k.val + m - 1, by omega⟩).2))) ↔
        z.1 ∈ NAry.hyperopAssocSlice idx NAryHyperAdd.hadd (fun t ↦ (v t).1) ∧
        z.2 ∈ NAry.hyperopAssocSlice idx NAryHyperAdd.hadd (fun t ↦ (v t).2) := by
      intro idx; simp only [NAry.mem_hyperopAssocSlice_iff]
      exact ⟨fun ⟨⟨y₁, y₂⟩, ⟨hy1, hy2⟩, hz1, hz2⟩ ↦ ⟨⟨y₁, hy1, hz1⟩, ⟨y₂, hy2, hz2⟩⟩,
        fun ⟨⟨y₁, hy1, hz1⟩, ⟨y₂, hy2, hz2⟩⟩ ↦ ⟨(y₁, y₂), ⟨hy1, hy2⟩, hz1, hz2⟩⟩
    rw [hslice i, hslice j,
      CanonicalNAryHypergroup.hadd_assoc i j hij (fun t ↦ (v t).1),
      CanonicalNAryHypergroup.hadd_assoc i j hij (fun t ↦ (v t).2)]
  hadd_comm σ v := by
    ext z
    change (z.1 ∈ NAryHyperAdd.hadd ((fun i : Fin m ↦ (v i).1) ∘ σ) ∧
      z.2 ∈ NAryHyperAdd.hadd ((fun i : Fin m ↦ (v i).2) ∘ σ)) ↔
      (z.1 ∈ NAryHyperAdd.hadd (fun i ↦ (v i).1) ∧
       z.2 ∈ NAryHyperAdd.hadd (fun i ↦ (v i).2))
    rw [CanonicalNAryHypergroup.hadd_comm σ, CanonicalNAryHypergroup.hadd_comm σ]
  hadd_zero x := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.ext_iff,
      prod_oneSlot_fst, prod_oneSlot_snd, Prod.fst_zero, Prod.snd_zero,
      CanonicalNAryHypergroup.hadd_zero]
  zero_unique e he := by
    refine Prod.ext (prod_zero_unique_fst e he)
      (prod_zero_unique_fst (e.2, e.1) fun ⟨x₂, x₁⟩ ↦ ?_)
    have h := he (x₁, x₂)
    ext ⟨p₂, p₁⟩; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.ext_iff]
    have h1 : (fun i : Fin m ↦ (NAry.oneSlot m (x₂, x₁) (e.2, e.1) i).1) =
        fun i : Fin m ↦ (NAry.oneSlot m (x₁, x₂) e i).2 := by
      ext i; simp only [NAry.oneSlot_apply]; split_ifs <;> rfl
    have h2 : (fun i : Fin m ↦ (NAry.oneSlot m (x₂, x₁) (e.2, e.1) i).2) =
        fun i : Fin m ↦ (NAry.oneSlot m (x₁, x₂) e i).1 := by
      ext i; simp only [NAry.oneSlot_apply]; split_ifs <;> rfl
    rw [h1, h2, and_comm]
    have hmem : (p₁, p₂) ∈ ({p : A₁ × A₂ |
        p.1 ∈ NAryHyperAdd.hadd (fun i ↦ (NAry.oneSlot m (x₁, x₂) e i).1) ∧
        p.2 ∈ NAryHyperAdd.hadd (fun i ↦ (NAry.oneSlot m (x₁, x₂) e i).2)}) ↔
        (p₁, p₂) = (x₁, x₂) := by rw [h]; rfl
    simpa [Prod.ext_iff, and_comm] using hmem
  zero_mem_hadd_neg x := by
    exact ⟨prod_twoSlot_fst m x (-x) 0 ▸ CanonicalNAryHypergroup.zero_mem_hadd_neg x.1,
      prod_twoSlot_snd m x (-x) 0 ▸ CanonicalNAryHypergroup.zero_mem_hadd_neg x.2⟩
  neg_unique x y h := by
    rcases h with ⟨h1, h2⟩
    rw [prod_twoSlot_fst] at h1; rw [prod_twoSlot_snd] at h2
    exact Prod.ext (CanonicalNAryHypergroup.neg_unique x.1 y.1 h1)
      (CanonicalNAryHypergroup.neg_unique x.2 y.2 h2)
  hadd_rev {x} {v} hx i := by
    exact ⟨prod_update_fst (fun j ↦ -v j) i x ▸ CanonicalNAryHypergroup.hadd_rev hx.1 i,
      prod_update_snd (fun j ↦ -v j) i x ▸ CanonicalNAryHypergroup.hadd_rev hx.2 i⟩
  two_le_mul := CommKrasnerMNHyperring.two_le_mul A₁
  hmul v :=
    (CommKrasnerMNHyperring.hmul (fun i ↦ (v i).1),
     CommKrasnerMNHyperring.hmul (fun i ↦ (v i).2))
  hmul_assoc i j hij v := by
    simp only [NAry.opAssocSlice_def, prod_ite_fst, prod_ite_snd]
    exact Prod.ext
      (CommKrasnerMNHyperring.hmul_assoc i j hij (fun t ↦ (v t).1))
      (CommKrasnerMNHyperring.hmul_assoc i j hij (fun t ↦ (v t).2))
  hmul_comm σ v := Prod.ext
    (CommKrasnerMNHyperring.hmul_comm σ (fun i ↦ (v i).1))
    (CommKrasnerMNHyperring.hmul_comm σ (fun i ↦ (v i).2))
  hmul_one x := by
    ext
    · change CommKrasnerMNHyperring.hmul (fun i ↦ (NAry.oneSlot n x (1 : A₁ × A₂) i).1) = x.1
      rw [prod_oneSlot_fst, Prod.fst_one, CommKrasnerMNHyperring.hmul_one]
    · change CommKrasnerMNHyperring.hmul (fun i ↦ (NAry.oneSlot n x (1 : A₁ × A₂) i).2) = x.2
      rw [prod_oneSlot_snd, Prod.snd_one, CommKrasnerMNHyperring.hmul_one]
  hmul_zero v := fun ⟨i, hi⟩ ↦ Prod.ext
    (CommKrasnerMNHyperring.hmul_zero (fun j ↦ (v j).1) ⟨i, congrArg Prod.fst hi⟩)
    (CommKrasnerMNHyperring.hmul_zero (fun j ↦ (v j).2) ⟨i, congrArg Prod.snd hi⟩)
  hmul_hadd i a x := by
    ext z; simp only [Set.mem_image, Set.mem_ofPred_eq]
    have hdist1 := CommKrasnerMNHyperring.hmul_hadd i (fun j ↦ (a j).1) (fun k ↦ (x k).1)
    have hdist2 := CommKrasnerMNHyperring.hmul_hadd i (fun j ↦ (a j).2) (fun k ↦ (x k).2)
    have hr1 : (fun k ↦ CommKrasnerMNHyperring.hmul (Function.update (fun j ↦ (a j).1) i (x k).1)) =
        (fun k ↦ CommKrasnerMNHyperring.hmul (fun j ↦ (Function.update a i (x k) j).1)) := by
      ext k; rw [prod_update_fst]
    have hr2 : (fun k ↦ CommKrasnerMNHyperring.hmul (Function.update (fun j ↦ (a j).2) i (x k).2)) =
        (fun k ↦ CommKrasnerMNHyperring.hmul (fun j ↦ (Function.update a i (x k) j).2)) := by
      ext k; rw [prod_update_snd]
    rw [hr1] at hdist1; rw [hr2] at hdist2
    constructor
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      constructor
      · rw [← hdist1]; exact ⟨u.1, h1, by simp [prod_update_fst]⟩
      · rw [← hdist2]; exact ⟨u.2, h2, by simp [prod_update_snd]⟩
    · rintro ⟨hz1, hz2⟩
      rw [← hdist1, Set.mem_image] at hz1; rw [← hdist2, Set.mem_image] at hz2
      rcases hz1 with ⟨u₁, h1, hzu1⟩; rcases hz2 with ⟨u₂, h2, hzu2⟩
      refine ⟨(u₁, u₂), ⟨h1, h2⟩, Prod.ext ?_ ?_⟩
      · dsimp only; rw [prod_update_fst]; exact hzu1
      · dsimp only; rw [prod_update_snd]; exact hzu2

/-- First coordinate projection `A₁ × A₂ → A₁` as a strong homomorphism. -/
def MNHyperringHom.fst (A₁ A₂ : Type*) {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n] :
    MNHyperringHom (A₁ × A₂) A₁ where
  toFun := Prod.fst
  map_zero' := rfl
  map_one' := rfl
  map_hadd' v := by
    ext x; simp only [Set.mem_image]
    constructor
    · rintro ⟨⟨p₁, p₂⟩, ⟨hp1, _⟩, rfl⟩; exact hp1
    · intro hx
      obtain ⟨y, hy⟩ := CanonicalNAryHypergroup.hadd_nonempty (fun i ↦ (v i).2)
      exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  map_hmul' _ := rfl

/-- Evaluation of `MNHyperringHom.fst`. -/
@[simp, grind =] theorem MNHyperringHom.fst_apply {A₁ A₂ : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n] (p : A₁ × A₂) :
    MNHyperringHom.fst A₁ A₂ p = p.1 := rfl

/-- Second coordinate projection `A₁ × A₂ → A₂` as a strong homomorphism. -/
def MNHyperringHom.snd (A₁ A₂ : Type*) {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n] :
    MNHyperringHom (A₁ × A₂) A₂ where
  toFun := Prod.snd
  map_zero' := rfl
  map_one' := rfl
  map_hadd' v := by
    ext y; simp only [Set.mem_image]
    constructor
    · rintro ⟨⟨p₁, p₂⟩, ⟨_, hp2⟩, rfl⟩; exact hp2
    · intro hy
      obtain ⟨x, hx⟩ := CanonicalNAryHypergroup.hadd_nonempty (fun i ↦ (v i).1)
      exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  map_hmul' _ := rfl

/-- Evaluation of `MNHyperringHom.snd`. -/
@[simp, grind =] theorem MNHyperringHom.snd_apply {A₁ A₂ : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n] (p : A₁ × A₂) :
    MNHyperringHom.snd A₁ A₂ p = p.2 := rfl

section ProdLemmas
variable {A₁ A₂ : Type*} {m n : ℕ}
  [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n]

/-- Membership characterization for `m`-ary hyperaddition in `A₁ × A₂`. -/
@[simp] theorem mem_hadd_prod_iff (v : Fin m → A₁ × A₂) (p : A₁ × A₂) :
    p ∈ NAryHyperAdd.hadd v ↔
      p.1 ∈ NAryHyperAdd.hadd (fun i ↦ (v i).1) ∧
      p.2 ∈ NAryHyperAdd.hadd (fun i ↦ (v i).2) := Iff.rfl

/-- Coordinatewise formula for `n`-ary multiplication in `A₁ × A₂`. -/
@[simp] theorem hmul_prod (v : Fin n → A₁ × A₂) :
    CommKrasnerMNHyperring.hmul v =
      (CommKrasnerMNHyperring.hmul (fun i ↦ (v i).1),
       CommKrasnerMNHyperring.hmul (fun i ↦ (v i).2)) := rfl

/-- Universal pairing `B → A₁ × A₂` of two inclusion homomorphisms. -/
def MNHyperringInclHom.prod {B : Type*} [CommKrasnerMNHyperring B m n]
    (f₁ : MNHyperringInclHom B A₁) (f₂ : MNHyperringInclHom B A₂) :
    MNHyperringInclHom B (A₁ × A₂) where
  toFun b := (f₁ b, f₂ b)
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_hadd_subset' v := by
    rintro _ ⟨b, hb, rfl⟩; exact ⟨f₁.mem_hadd_map hb, f₂.mem_hadd_map hb⟩
  map_hmul' v := by ext <;> simp [Function.comp_def]

/-- Evaluation of `MNHyperringInclHom.prod`. -/
@[simp, grind =] theorem MNHyperringInclHom.prod_apply {B : Type*}
    [CommKrasnerMNHyperring B m n]
    (f₁ : MNHyperringInclHom B A₁) (f₂ : MNHyperringInclHom B A₂) (b : B) :
    MNHyperringInclHom.prod f₁ f₂ b = (f₁ b, f₂ b) := rfl

/-- Universal pairing `B → A₁ × A₂` of two strong homomorphisms whenever `B` has
single-valued `m`-ary hyperaddition. -/
def MNHyperringHom.prod {B : Type*} [CommKrasnerMNHyperring B m n]
    (f₁ : MNHyperringHom B A₁) (f₂ : MNHyperringHom B A₂)
    (hB : ∀ v : Fin m → B, (NAryHyperAdd.hadd v).Subsingleton) :
    MNHyperringHom B (A₁ × A₂) where
  toFun b := (f₁ b, f₂ b)
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_hadd' v := by
    ext p; simp only [Set.mem_image, mem_hadd_prod_iff]
    constructor
    · rintro ⟨b, hb, rfl⟩; exact ⟨f₁.toInclHom.mem_hadd_map hb, f₂.toInclHom.mem_hadd_map hb⟩
    · rintro ⟨hp1, hp2⟩
      change p.1 ∈ NAryHyperAdd.hadd (f₁ ∘ v) at hp1
      change p.2 ∈ NAryHyperAdd.hadd (f₂ ∘ v) at hp2
      rw [← f₁.map_hadd] at hp1; rw [← f₂.map_hadd] at hp2
      rcases hp1 with ⟨b₁, hb₁, hfb₁⟩; rcases hp2 with ⟨b₂, hb₂, hfb₂⟩
      exact ⟨b₁, hb₁, Prod.ext hfb₁ ((hB v hb₁ hb₂) ▸ hfb₂)⟩
  map_hmul' v := by ext <;> simp [Function.comp_def]

/-- Evaluation of `MNHyperringHom.prod`. -/
@[simp, grind =] theorem MNHyperringHom.prod_apply {B : Type*} [CommKrasnerMNHyperring B m n]
    (f₁ : MNHyperringHom B A₁) (f₂ : MNHyperringHom B A₂)
    (hB : ∀ v : Fin m → B, (NAryHyperAdd.hadd v).Subsingleton) (b : B) :
    MNHyperringHom.prod f₁ f₂ hB b = (f₁ b, f₂ b) := rfl

end ProdLemmas

private lemma pi_ite_apply {ι : Type*} {A : ι → Type*} (c₁ c₂ : Prop)
    [Decidable c₁] [Decidable c₂] (x y z : ∀ r, A r) (r : ι) :
    (if c₁ then x else if c₂ then y else z) r =
      if c₁ then x r else if c₂ then y r else z r := by split_ifs <;> rfl

private lemma pi_oneSlot_apply {ι : Type*} {A : ι → Type*} (k : ℕ) (x y : ∀ r, A r) (r : ι) :
    (fun i : Fin k ↦ NAry.oneSlot k x y i r) = NAry.oneSlot k (x r) (y r) := by
  ext i; simp only [NAry.oneSlot_apply]; split_ifs <;> rfl

private lemma pi_twoSlot_apply {ι : Type*} {A : ι → Type*} (k : ℕ) (x y z : ∀ r, A r) (r : ι) :
    (fun i : Fin k ↦ NAry.twoSlot k x y z i r) = NAry.twoSlot k (x r) (y r) (z r) := by
  ext i; simp only [NAry.twoSlot_apply]; split_ifs <;> rfl

private lemma pi_update_apply {ι : Type*} {A : ι → Type*} {k : ℕ} (v : Fin k → ∀ r, A r)
    (i : Fin k) (x : ∀ r, A r) (r : ι) :
    (fun j : Fin k ↦ Function.update v i x j r) =
      Function.update (fun j ↦ v j r) i (x r) := by
  ext j; rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]

/-- Indexed direct product `∀ j, A j` of commutative Krasner `(m, n)`-hyperrings under explicit
arity bounds `2 ≤ m` and `2 ≤ n`. -/
@[instance_reducible]
def commKrasnerMNHyperringPi {ι : Type*} {A : ι → Type*} {m n : ℕ}
    [∀ j, CommKrasnerMNHyperring (A j) m n] (hm : 2 ≤ m) (hn : 2 ≤ n) :
    CommKrasnerMNHyperring (∀ j, A j) m n where
  toZero := Pi.instZero
  toOne := Pi.instOne
  toNeg := Pi.instNeg
  hadd v := {f : ∀ j, A j | ∀ j, f j ∈ NAryHyperAdd.hadd (fun i ↦ v i j)}
  two_le_add := hm
  hadd_nonempty v := by
    choose f hf using fun j ↦ CanonicalNAryHypergroup.hadd_nonempty (fun i ↦ v i j)
    exact ⟨f, hf⟩
  hadd_assoc i j hij v := by
    ext z; simp only [NAry.mem_hyperopAssocSlice_iff, Set.mem_ofPred_eq, pi_ite_apply]
    have hslice : ∀ idx : Fin m,
        (∃ y : ∀ r, A r,
          (∀ r, y r ∈ NAryHyperAdd.hadd (fun k : Fin m ↦ v ⟨idx.val + k.val, by omega⟩ r)) ∧
          (∀ r, z r ∈ NAryHyperAdd.hadd (fun k : Fin m ↦
            if k.val < idx.val then v ⟨k.val, by omega⟩ r
            else if k.val = idx.val then y r
            else v ⟨k.val + m - 1, by omega⟩ r))) ↔
        ∀ r, z r ∈ NAry.hyperopAssocSlice idx NAryHyperAdd.hadd (fun t ↦ v t r) := by
      intro idx; simp only [NAry.mem_hyperopAssocSlice_iff]
      exact ⟨fun ⟨y, hy1, hy2⟩ r ↦ ⟨y r, hy1 r, hy2 r⟩,
        fun h ↦ by choose y hy1 hy2 using h; exact ⟨y, hy1, hy2⟩⟩
    rw [hslice i, hslice j]
    exact forall_congr' fun r ↦ by
      rw [CanonicalNAryHypergroup.hadd_assoc i j hij (fun t ↦ v t r)]
  hadd_comm σ v := by
    ext z; simp only [Set.mem_ofPred_eq]
    refine forall_congr' fun r ↦ ?_
    change (z r ∈ NAryHyperAdd.hadd ((fun i : Fin m ↦ v i r) ∘ σ)) ↔
      z r ∈ NAryHyperAdd.hadd (fun i : Fin m ↦ v i r)
    rw [CanonicalNAryHypergroup.hadd_comm σ]
  hadd_zero x := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, funext_iff,
      pi_oneSlot_apply, Pi.zero_apply, CanonicalNAryHypergroup.hadd_zero]
  zero_unique e he := by
    classical
    ext r₀
    refine CanonicalNAryHypergroup.zero_unique (e r₀) fun x ↦ ?_
    let f : ∀ r, A r := fun r ↦ if h : r = r₀ then h ▸ x else 0
    have hf_eq := he f; have hfr0 : f r₀ = x := by simp [f]
    ext y; simp only [Set.mem_singleton_iff]
    constructor
    · intro hy
      have hg_mem : Function.update f r₀ y ∈ ({f' : ∀ r, A r |
          ∀ r, f' r ∈ NAryHyperAdd.hadd (fun i ↦ NAry.oneSlot m f e i r)}) := by
        intro r; rcases eq_or_ne r r₀ with rfl | hr
        · rw [Function.update_self, pi_oneSlot_apply, hfr0]; exact hy
        · have hf_mem : f ∈ ({f' : ∀ r, A r |
              ∀ r, f' r ∈ NAryHyperAdd.hadd (fun i ↦ NAry.oneSlot m f e i r)}) := by
            rw [hf_eq]; rfl
          rw [Function.update_of_ne hr]; exact hf_mem r
      rw [hf_eq, Set.mem_singleton_iff] at hg_mem
      have hyx : Function.update f r₀ y r₀ = f r₀ := congrFun hg_mem r₀
      rw [Function.update_self, hfr0] at hyx; exact hyx
    · rintro rfl
      have hf_mem : f ∈ ({f' : ∀ r, A r |
          ∀ r, f' r ∈ NAryHyperAdd.hadd (fun i ↦ NAry.oneSlot m f e i r)}) := by
        rw [hf_eq]; rfl
      have hr0 := hf_mem r₀; rw [pi_oneSlot_apply, hfr0] at hr0; exact hr0
  zero_mem_hadd_neg x r := by
    rw [pi_twoSlot_apply]; exact CanonicalNAryHypergroup.zero_mem_hadd_neg (x r)
  neg_unique x y h := by
    ext r; have hr := h r; rw [pi_twoSlot_apply] at hr
    exact CanonicalNAryHypergroup.neg_unique (x r) (y r) hr
  hadd_rev {x} {v} hx i r := by
    have hr := hx r; rw [pi_update_apply]
    exact CanonicalNAryHypergroup.hadd_rev hr i
  two_le_mul := hn
  hmul v r := CommKrasnerMNHyperring.hmul (fun i ↦ v i r)
  hmul_assoc i j hij v := by
    ext r; simp only [NAry.opAssocSlice_def, pi_ite_apply]
    exact CommKrasnerMNHyperring.hmul_assoc i j hij (fun t ↦ v t r)
  hmul_comm σ v := by ext r; exact CommKrasnerMNHyperring.hmul_comm σ (fun i ↦ v i r)
  hmul_one x := by
    ext r
    rw [pi_oneSlot_apply, Pi.one_apply, CommKrasnerMNHyperring.hmul_one]
  hmul_zero v := fun ⟨i, hi⟩ ↦ by
    ext r; exact CommKrasnerMNHyperring.hmul_zero (fun j ↦ v j r) ⟨i, congrFun hi r⟩
  hmul_hadd i a x := by
    ext w; simp only [Set.mem_image, Set.mem_ofPred_eq]
    have hcoord : ∀ r,
        (∃ u_r : A r,
          u_r ∈ NAryHyperAdd.hadd (fun k : Fin m ↦ x k r) ∧
          CommKrasnerMNHyperring.hmul (fun j : Fin n ↦
            Function.update (fun j' ↦ a j' r) i u_r j) = w r) ↔
        w r ∈ NAryHyperAdd.hadd (fun k : Fin m ↦
          CommKrasnerMNHyperring.hmul (fun j : Fin n ↦ Function.update a i (x k) j r)) := by
      intro r
      have hdist := CommKrasnerMNHyperring.hmul_hadd i (fun j' ↦ a j' r) (fun k ↦ x k r)
      have hrhs : (fun k : Fin m ↦
          CommKrasnerMNHyperring.hmul (Function.update (fun j' ↦ a j' r) i (x k r))) =
          (fun k : Fin m ↦
            CommKrasnerMNHyperring.hmul (fun j : Fin n ↦
              Function.update a i (x k) j r)) := by
        ext k; rw [pi_update_apply]
      rw [hrhs] at hdist; rw [← hdist, Set.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩ r
      refine (hcoord r).mp ⟨u r, hu r, ?_⟩
      dsimp only; rw [pi_update_apply]
    · intro hw
      choose u hu1 hu2 using fun r ↦ (hcoord r).mpr (hw r)
      exact ⟨u, hu1, funext fun r ↦ by rw [← hu2 r, pi_update_apply]⟩

/-- Typeclass instance for indexed direct products `∀ j, A j` of commutative Krasner
`(m, n)`-hyperrings when `[Fact (2 ≤ m)]` and `[Fact (2 ≤ n)]` are available. -/
instance instCommKrasnerMNHyperringPi {ι : Type*} {A : ι → Type*} {m n : ℕ}
    [∀ j, CommKrasnerMNHyperring (A j) m n] [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    CommKrasnerMNHyperring (∀ j, A j) m n :=
  commKrasnerMNHyperringPi Fact.out Fact.out

section PiLemmas
variable {ι : Type*} {A : ι → Type*} {m n : ℕ}
  [∀ j, CommKrasnerMNHyperring (A j) m n] [Fact (2 ≤ m)] [Fact (2 ≤ n)]

/-- Coordinatewise characterization of `m`-ary hyperaddition in `∀ j, A j`. -/
@[simp] theorem mem_hadd_pi_iff (v : Fin m → ∀ j, A j) (f : ∀ j, A j) :
    f ∈ NAryHyperAdd.hadd v ↔ ∀ j, f j ∈ NAryHyperAdd.hadd (fun i ↦ v i j) := Iff.rfl

/-- Coordinatewise formula for `n`-ary multiplication in `∀ j, A j`. -/
@[simp] theorem hmul_pi (v : Fin n → ∀ j, A j) (j : ι) :
    CommKrasnerMNHyperring.hmul v j = CommKrasnerMNHyperring.hmul (fun i ↦ v i j) := rfl

/-- Evaluation projection `(∀ i, A i) → A j` as a strong homomorphism. -/
def MNHyperringHom.eval (j : ι) : MNHyperringHom (∀ i, A i) (A j) where
  toFun f := f j
  map_zero' := rfl
  map_one' := rfl
  map_hadd' v := by
    classical
    ext y; simp only [Set.mem_image, mem_hadd_pi_iff]
    constructor
    · rintro ⟨_, hf, rfl⟩; exact hf j
    · intro hy
      choose g hg using fun i ↦ CanonicalNAryHypergroup.hadd_nonempty (fun k ↦ v k i)
      refine ⟨Function.update g j y, fun i ↦ ?_, Function.update_self j y g⟩
      rcases eq_or_ne i j with rfl | hij
      · simpa [Function.comp_def] using hy
      · simpa [hij] using hg i
  map_hmul' _ := rfl

/-- Evaluation of `MNHyperringHom.eval`. -/
@[simp, grind =] theorem MNHyperringHom.eval_apply (j : ι) (f : ∀ i, A i) :
    MNHyperringHom.eval j f = f j := rfl

/-- Universal tupling `B → ∀ j, A j` of a family of inclusion homomorphisms. -/
def MNHyperringInclHom.pi {B : Type*} [CommKrasnerMNHyperring B m n]
    (f : ∀ j, MNHyperringInclHom B (A j)) :
    MNHyperringInclHom B (∀ j, A j) where
  toFun b j := f j b
  map_zero' := by ext j; simp
  map_one' := by ext j; simp
  map_hadd_subset' v := by
    rintro _ ⟨b, hb, rfl⟩ j; exact (f j).mem_hadd_map hb
  map_hmul' v := by ext j; simp [Function.comp_def]

/-- Evaluation of `MNHyperringInclHom.pi`. -/
@[simp, grind =] theorem MNHyperringInclHom.pi_apply {B : Type*} [CommKrasnerMNHyperring B m n]
    (f : ∀ j, MNHyperringInclHom B (A j)) (b : B) (j : ι) :
    MNHyperringInclHom.pi f b j = f j b := rfl

/-- Universal tupling `B → ∀ j, A j` of a family of strong homomorphisms whenever `B` has
single-valued `m`-ary hyperaddition. -/
def MNHyperringHom.pi {B : Type*} [CommKrasnerMNHyperring B m n]
    (f : ∀ j, MNHyperringHom B (A j))
    (hB : ∀ v : Fin m → B, (NAryHyperAdd.hadd v).Subsingleton) :
    MNHyperringHom B (∀ j, A j) where
  toFun b j := f j b
  map_zero' := by ext j; simp
  map_one' := by ext j; simp
  map_hadd' v := by
    ext g; simp only [Set.mem_image, mem_hadd_pi_iff]
    constructor
    · rintro ⟨b, hb, rfl⟩ j; exact (f j).toInclHom.mem_hadd_map hb
    · intro hg
      obtain ⟨b₀, hb₀⟩ := CanonicalNAryHypergroup.hadd_nonempty v
      refine ⟨b₀, hb₀, funext fun j ↦ ?_⟩
      have hgj : g j ∈ NAryHyperAdd.hadd (f j ∘ v) := hg j
      rw [← (f j).map_hadd] at hgj
      rcases hgj with ⟨b, hb, hfb⟩
      exact (hB v hb hb₀) ▸ hfb
  map_hmul' v := by ext j; simp [Function.comp_def]

/-- Evaluation of `MNHyperringHom.pi`. -/
@[simp, grind =] theorem MNHyperringHom.pi_apply {B : Type*} [CommKrasnerMNHyperring B m n]
    (f : ∀ j, MNHyperringHom B (A j))
    (hB : ∀ v : Fin m → B, (NAryHyperAdd.hadd v).Subsingleton) (b : B) (j : ι) :
    MNHyperringHom.pi f hB b j = f j b := rfl

end PiLemmas

/-- Any discrete `m`-ary hyperring `DiscreteMN R m n` has subsingleton hyperaddition, enabling
universal product pairing `MNHyperringHom.prod` and `MNHyperringHom.pi`. -/
theorem DiscreteMN.hadd_subsingleton {R : Type*} {m n : ℕ} [AddCommMonoid R]
    (v : Fin m → DiscreteMN R m n) : (NAryHyperAdd.hadd v).Subsingleton := by
  rw [DiscreteMN.hadd_apply]; exact Set.subsingleton_singleton

end Product

/-! ### Section 3: Binary-to-`(2, n)` Krasner Hyperring Bridge -/

private lemma foldr_mul_ofFn_eq_prod {R : Type*} [CommMonoid R] {k : ℕ} (v : Fin k → R) :
    (List.ofFn v).foldr (· * ·) 1 = ∏ i : Fin k, v i := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.ofFn_succ, List.foldr_cons, ih, Fin.prod_univ_succ]

private lemma fin_prod_assocSlice {M : Type*} [CommMonoid M] {k : ℕ} (i : Fin k)
    (f : Fin (2 * k - 1) → M) :
    (∏ j : Fin k,
      if j.val < i.val then f ⟨j.val, by omega⟩
      else if j.val = i.val then ∏ r : Fin k, f ⟨i.val + r.val, by omega⟩
      else f ⟨j.val + k - 1, by omega⟩) =
    ∏ t : Fin (2 * k - 1), f t := by
  have hi : i.val < k := i.isLt
  have hk1 : k = i.val + (1 + (k - 1 - i.val)) := by omega
  have h2k : 2 * k - 1 = i.val + (k + (k - 1 - i.val)) := by omega
  let G : Fin k → M := fun j ↦
    if j.val < i.val then f ⟨j.val, by omega⟩
    else if j.val = i.val then ∏ r : Fin k, f ⟨i.val + r.val, by omega⟩
    else f ⟨j.val + k - 1, by omega⟩
  change (∏ j : Fin k, G j) = ∏ t : Fin (2 * k - 1), f t
  rw [← Equiv.prod_comp (finCongr hk1).symm G, Fin.prod_univ_add, Fin.prod_univ_add,
    ← Equiv.prod_comp (finCongr h2k).symm f, Fin.prod_univ_add, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun x _ ↦ ?_
    dsimp only [G]; split_ifs with h1 h2
    · congr 1
    · simp at h2; have hlt := x.isLt; omega
    · simp at h1
  · congr 1
    · rw [Fin.prod_univ_one]; dsimp only [G]; split_ifs with h1 h2
      · simp at h1
      · refine Finset.prod_congr rfl fun r _ ↦ ?_; congr 1
      · simp at h2
    · refine Finset.prod_congr rfl fun z _ ↦ ?_
      dsimp only [G]; split_ifs with h1 h2
      · simp at h1
      · simp at h2
      · congr 1; ext; simp; omega

private lemma krasnerHom_map_prod {R S ι : Type*} [CommKrasnerHyperring R]
    [CommKrasnerHyperring S] (f : KrasnerHom R S) (hf1 : f 1 = 1)
    (g : ι → R) (s : Finset ι) :
    f (∏ i ∈ s, g i) = ∏ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf1]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, f.map_mul, ih]

/-- Lifts any binary commutative Krasner hyperring `R` to a commutative Krasner
`(2, n)`-hyperring for any `n ≥ 2`, with binary hyperaddition `v ↦ HyperAdd.hadd (v 0) (v 1)`
and right-folded `n`-ary multiplication `v ↦ (List.ofFn v).foldr (· * ·) 1`. -/
@[instance_reducible]
def CommKrasnerHyperring.toCommKrasnerMNHyperring (R : Type*) [CommKrasnerHyperring R]
    {n : ℕ} (hn : 2 ≤ n) : CommKrasnerMNHyperring R 2 n where
  hadd v := HyperAdd.hadd (v 0) (v 1)
  two_le_add := le_rfl
  hadd_nonempty v := Polygroup.hadd_nonempty (v 0) (v 1)
  hadd_assoc i j hij v := by
    have hi0 : i = 0 := by ext; omega
    have hj1 : j = 1 := by ext; omega
    subst hi0 hj1
    rw [NAry.hyperopAssocSlice_def, NAry.hyperopAssocSlice_def]
    have h := Polygroup.hadd_assoc (v 0) (v 1) (v 2)
    rw [haddRight_def, Hyperop.hopRight_def, haddLeft_def, Hyperop.hopLeft_def] at h
    exact h
  hadd_comm σ v := by
    rcases (by omega : (σ 0).val = 0 ∨ (σ 0).val = 1) with h0 | h0
    · have h0' : σ 0 = 0 := Fin.ext h0
      have h1' : σ 1 = 1 := by
        by_contra h
        exact absurd (σ.injective ((Fin.ext (by omega : (σ 1).val = 0)).trans h0'.symm))
          (by decide)
      rw [Function.comp_apply, Function.comp_apply, h0', h1']
    · have h0' : σ 0 = 1 := Fin.ext h0
      have h1' : σ 1 = 0 := by
        by_contra h
        exact absurd (σ.injective ((Fin.ext (by omega : (σ 1).val = 1)).trans h0'.symm))
          (by decide)
      rw [Function.comp_apply, Function.comp_apply, h0', h1']
      exact AddCanonicalHypergroup.hadd_comm (v 1) (v 0)
  hadd_zero x := by simp [Polygroup.hadd_zero]
  zero_unique e he := by
    have h0 := he 0
    change HyperAdd.hadd (NAry.oneSlot 2 (0 : R) e 0) (NAry.oneSlot 2 (0 : R) e 1) = {0} at h0
    simp only [NAry.oneSlot_zero, Polygroup.zero_hadd, Set.singleton_eq_singleton_iff] at h0
    exact h0
  zero_mem_hadd_neg x := by simp
  neg_unique x y h := by
    change (0 : R) ∈ HyperAdd.hadd (NAry.twoSlot 2 x y 0 0) (NAry.twoSlot 2 x y 0 1) at h
    simp only [NAry.twoSlot_zero, Polygroup.zero_mem_hadd_iff] at h
    exact h
  hadd_rev {x} {v} hx i := by
    change x ∈ HyperAdd.hadd (v 0) (v 1) at hx
    have hrev := Polygroup.mem_hadd_rev hx
    rcases (by omega : i.val = 0 ∨ i.val = 1) with hi | hi
    · have hi' : i = 0 := Fin.ext hi; subst hi'
      change v 0 ∈ HyperAdd.hadd (Function.update (fun j ↦ -v j) 0 x 0)
        (Function.update (fun j ↦ -v j) 0 x 1)
      simp [hrev.1]
    · have hi' : i = 1 := Fin.ext hi; subst hi'
      change v 1 ∈ HyperAdd.hadd (Function.update (fun j ↦ -v j) 1 x 0)
        (Function.update (fun j ↦ -v j) 1 x 1)
      simp [hrev.2]
  two_le_mul := hn
  hmul v := (List.ofFn v).foldr (· * ·) 1
  hmul_assoc i j _ v := by
    simp only [NAry.opAssocSlice_def, foldr_mul_ofFn_eq_prod]
    exact (fin_prod_assocSlice i v).trans (fin_prod_assocSlice j v).symm
  hmul_comm σ v := by simp only [foldr_mul_ofFn_eq_prod]; exact Equiv.prod_comp σ v
  hmul_one x := by
    simp only [foldr_mul_ofFn_eq_prod]
    have hn1 : n = 1 + (n - 1) := by omega
    rw [← Equiv.prod_comp (finCongr hn1).symm (NAry.oneSlot n x 1),
      Fin.prod_univ_add, Fin.prod_univ_one]
    have hfst : NAry.oneSlot n x 1 ((finCongr hn1).symm (Fin.castAdd (n - 1) 0)) = x := by
      rw [NAry.oneSlot_apply]; rfl
    have hsnd : (∏ r : Fin (n - 1),
        NAry.oneSlot n x 1 ((finCongr hn1).symm (Fin.natAdd 1 r))) = 1 :=
      Finset.prod_eq_one fun r _ ↦ NAry.oneSlot_of_pos _ _ (by simp)
    rw [hfst, hsnd, mul_one]
  hmul_zero v := fun ⟨i, hi⟩ ↦ by
    rw [foldr_mul_ofFn_eq_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  hmul_hadd i a x := by
    simp only [foldr_mul_ofFn_eq_prod]
    have hprod : ∀ u : R,
        (∏ j : Fin n, Function.update a i u j) = u * ∏ j ∈ Finset.univ.erase i, a j := by
      intro u
      rw [← Finset.mul_prod_erase Finset.univ (Function.update a i u) (Finset.mem_univ i),
        Function.update_self]
      congr 1; exact Finset.prod_congr rfl fun j hj ↦
        Function.update_of_ne (Finset.ne_of_mem_erase hj) u a
    simp_rw [hprod]
    exact NonUnitalKrasnerHyperring.hadd_mul (x 0) (x 1) (∏ j ∈ Finset.univ.erase i, a j)

namespace CommKrasnerHyperring

/-- Hyperaddition in `toCommKrasnerMNHyperring R hn` agrees with binary `HyperAdd.hadd`. -/
@[simp] theorem toCommKrasnerMNHyperring_hadd (R : Type*) [CommKrasnerHyperring R]
    {n : ℕ} (hn : 2 ≤ n) (v : Fin 2 → R) :
    @NAryHyperAdd.hadd R 2
      (CommKrasnerHyperring.toCommKrasnerMNHyperring R hn).toNAryHyperAdd v =
      HyperAdd.hadd (v 0) (v 1) := rfl

/-- `n`-ary multiplication in `toCommKrasnerMNHyperring R hn` agrees with `foldr (· * ·) 1`. -/
@[simp] theorem toCommKrasnerMNHyperring_hmul (R : Type*) [CommKrasnerHyperring R]
    {n : ℕ} (hn : 2 ≤ n) (v : Fin n → R) :
    @CommKrasnerMNHyperring.hmul R 2 n
      (CommKrasnerHyperring.toCommKrasnerMNHyperring R hn) v =
      (List.ofFn v).foldr (· * ·) 1 := rfl

/-- Derived binary hyperaddition `haddTwo` in `toCommKrasnerMNHyperring R hn` equals
`HyperAdd.hadd`. -/
@[simp] theorem toCommKrasnerMNHyperring_haddTwo (R : Type*) [CommKrasnerHyperring R]
    {n : ℕ} (hn : 2 ≤ n) (x y : R) :
    @CanonicalNAryHypergroup.haddTwo R 2
      (CommKrasnerHyperring.toCommKrasnerMNHyperring R hn).toCanonicalNAryHypergroup x y =
      HyperAdd.hadd x y := rfl

/-- Derived binary multiplication `mulTwo` in `toCommKrasnerMNHyperring R hn` equals `x * y`. -/
@[simp] theorem toCommKrasnerMNHyperring_mulTwo (R : Type*) [CommKrasnerHyperring R]
    {n : ℕ} (hn : 2 ≤ n) (x y : R) :
    @CommKrasnerMNHyperring.mulTwo R 2 n
      (CommKrasnerHyperring.toCommKrasnerMNHyperring R hn) x y = x * y := by
  rw [@CommKrasnerMNHyperring.mulTwo_def R 2 n
    (CommKrasnerHyperring.toCommKrasnerMNHyperring R hn),
    toCommKrasnerMNHyperring_hmul, foldr_mul_ofFn_eq_prod]
  have hn2 : n = 2 + (n - 2) := by omega
  rw [← Equiv.prod_comp (finCongr hn2).symm (NAry.twoSlot n x y 1),
    Fin.prod_univ_add, Fin.prod_univ_two]
  have h0 : NAry.twoSlot n x y 1 ((finCongr hn2).symm (Fin.castAdd (n - 2) 0)) = x := by
    rw [NAry.twoSlot_apply]; rfl
  have h1 : NAry.twoSlot n x y 1 ((finCongr hn2).symm (Fin.castAdd (n - 2) 1)) = y := by
    rw [NAry.twoSlot_apply]; rfl
  have htail : (∏ r : Fin (n - 2),
      NAry.twoSlot n x y 1 ((finCongr hn2).symm (Fin.natAdd 2 r))) = 1 :=
    Finset.prod_eq_one fun r _ ↦ NAry.twoSlot_of_two_le _ _ _ (by simp)
  rw [h0, h1, htail, mul_one]

/-- Derived natural powers `mpow` in `toCommKrasnerMNHyperring R hn` equal `x ^ k`. -/
@[simp] theorem toCommKrasnerMNHyperring_mpow (R : Type*) [CommKrasnerHyperring R]
    {n : ℕ} (hn : 2 ≤ n) (x : R) (k : ℕ) :
    @CommKrasnerMNHyperring.mpow R 2 n
      (CommKrasnerHyperring.toCommKrasnerMNHyperring R hn) x k = x ^ k := by
  induction k with
  | zero =>
      rw [@CommKrasnerMNHyperring.mpow_zero R 2 n
        (CommKrasnerHyperring.toCommKrasnerMNHyperring R hn)]
      simp
  | succ k ih =>
      rw [@CommKrasnerMNHyperring.mpow_succ R 2 n
        (CommKrasnerHyperring.toCommKrasnerMNHyperring R hn),
        toCommKrasnerMNHyperring_mulTwo, ih, pow_succ]

end CommKrasnerHyperring

/-- Lifts a unital binary `KrasnerHom R S` to a `(2, n)`-hyperring homomorphism. -/
def KrasnerHom.toMNHyperringHom {R S : Type*} [CommKrasnerHyperring R]
    [CommKrasnerHyperring S] {n : ℕ} (hn : 2 ≤ n)
    (f : KrasnerHom R S) (hf1 : f 1 = 1) :
    @MNHyperringHom R S 2 n
      (CommKrasnerHyperring.toCommKrasnerMNHyperring R hn)
      (CommKrasnerHyperring.toCommKrasnerMNHyperring S hn) :=
  @MNHyperringHom.mk R S 2 n
    (CommKrasnerHyperring.toCommKrasnerMNHyperring R hn)
    (CommKrasnerHyperring.toCommKrasnerMNHyperring S hn)
    f f.map_zero hf1
    (fun v ↦ f.image_hadd (v 0) (v 1))
    (fun v ↦ by
      rw [CommKrasnerHyperring.toCommKrasnerMNHyperring_hmul,
        CommKrasnerHyperring.toCommKrasnerMNHyperring_hmul,
        foldr_mul_ofFn_eq_prod, foldr_mul_ofFn_eq_prod]
      exact krasnerHom_map_prod f hf1 v Finset.univ)

/-- Lifts a binary `KrasnerEquiv R S` to a `(2, n)`-hyperring isomorphism. -/
def KrasnerEquiv.toMNHyperringEquiv {R S : Type*} [CommKrasnerHyperring R]
    [CommKrasnerHyperring S] {n : ℕ} (hn : 2 ≤ n) (e : KrasnerEquiv R S) :
    @MNHyperringEquiv R S 2 n
      (CommKrasnerHyperring.toCommKrasnerMNHyperring R hn)
      (CommKrasnerHyperring.toCommKrasnerMNHyperring S hn) :=
  @MNHyperringEquiv.mk R S 2 n
    (CommKrasnerHyperring.toCommKrasnerMNHyperring R hn)
    (CommKrasnerHyperring.toCommKrasnerMNHyperring S hn)
    e.toEquiv e.map_zero e.map_one
    (fun v ↦ e.image_hadd (v 0) (v 1))
    (fun v ↦ by
      rw [CommKrasnerHyperring.toCommKrasnerMNHyperring_hmul,
        CommKrasnerHyperring.toCommKrasnerMNHyperring_hmul,
        foldr_mul_ofFn_eq_prod, foldr_mul_ofFn_eq_prod]
      exact krasnerHom_map_prod e.toKrasnerHom e.map_one v Finset.univ)

/-- Nontrivial genuinely multivalued commutative Krasner `(2, n)`-hyperring witness for every
`n ≥ 2`, obtained by lifting Krasner's two-element quotient hyperfield `ℚ / ℚˣ` via
`CommKrasnerHyperring.toCommKrasnerMNHyperring`. -/
theorem exists_multivalued_commKrasnerTwoNHyperring {n : ℕ} (hn : 2 ≤ n) :
    ∃ A : Type, Nontrivial A ∧ ∃ hA : CommKrasnerMNHyperring A 2 n,
      ∃ v : Fin 2 → A, ∃ x y : A, x ∈ @NAryHyperAdd.hadd A 2 hA.toNAryHyperAdd v ∧
        y ∈ @NAryHyperAdd.hadd A 2 hA.toNAryHyperAdd v ∧ x ≠ y := by
  let Q := KrasnerQuotient (⊤ : Subgroup ℚˣ)
  let hQ : CommKrasnerMNHyperring Q 2 n := CommKrasnerHyperring.toCommKrasnerMNHyperring Q hn
  have h11 : HyperAdd.hadd (1 : Q) 1 = {0, 1} := krasnerQuotientRatTop_hadd_one_one
  refine ⟨Q, inferInstance, hQ, fun _ ↦ 1, 0, 1, ?_, ?_, zero_ne_one⟩
  · rw [CommKrasnerHyperring.toCommKrasnerMNHyperring_hadd, h11]; simp
  · rw [CommKrasnerHyperring.toCommKrasnerMNHyperring_hadd, h11]; simp

end
