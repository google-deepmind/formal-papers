module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Closure
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Localization.Submodule

import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

/-!
# Semistar Operations on Commutative Rings with Zero Divisors

For an arbitrary commutative ring $R$ with total quotient ring $K$ (`IsFractionRing R K`, without
`[IsDomain R]`), this module develops bundled generalized star-like closure operations
`PaperLib.RingTheory.RingStarOperation R K` on `Submodule R K`.

## Main definitions

- `PaperLib.RingTheory.RingStarOperation`, `PaperLib.RingTheory.dRingStarOperation`,
  `PaperLib.RingTheory.RingStarOperation.instOrderBot`: bundled generalized star-like closure
  operations on `Submodule R K` satisfying `x • s E ≤ s (x • E)` for all `x : K` and commuting
  with scaling by units `u : Kˣ`, with identity bottom element `⊥`.
- `PaperLib.RingTheory.ringColon`, `PaperLib.RingTheory.vRingStarOperation`: residual dual
  $(1 :_K E)$ and divisorial $v$-operation $E \mapsto (1 :_K (1 :_K E))$ over rings with zero
  divisors.
- `PaperLib.RingTheory.RingStarOperation.finitary`,
  `PaperLib.RingTheory.RingStarOperation.IsFinitary`,
  `PaperLib.RingTheory.tRingStarOperation`: finitary companion and $t$-operation.
- `PaperLib.RingTheory.RingStarOperation.idealClosure`,
  `PaperLib.RingTheory.RingStarOperation.IsQuasiIdeal`,
  `PaperLib.RingTheory.RingStarOperation.IsStarFinite`: ideal closure, quasi-ideals, and
  star-finite submodules.

## Main results

- `PaperLib.RingTheory.RingStarOperation.map_smul_of_mem_nonZeroDivisors`,
  `PaperLib.RingTheory.RingStarOperation.map_mul`,
  `PaperLib.RingTheory.RingStarOperation.map_sup`,
  `PaperLib.RingTheory.RingStarOperation.map_add`,
  `PaperLib.RingTheory.RingStarOperation.isClosed_inf`: multiplicative and lattice calculus.
- `PaperLib.RingTheory.ringColon_ringColon_ringColon`,
  `PaperLib.RingTheory.RingStarOperation.iSup_apply_of_directed`,
  `PaperLib.RingTheory.RingStarOperation.isStarFinite_map_iff_exists_ideal_fg_le`: triple-colon
  stabilization, directed-supremum commutation, and finitely generated subideal descent.
- `PaperLib.RingTheory.RingStarOperation.IsQuasiIdeal.of_mem_minimalPrimes`: El Baghdadi–Fontana
  minimal-prime quasi-closedness for finitary operations on rings with zero divisors.
- `PaperLib.RingTheory.bot_lt_vRingStarOperation_zmodFour`,
  `PaperLib.RingTheory.bot_lt_tRingStarOperation_zmodFour`,
  `PaperLib.RingTheory.intProdDyadic`,
  `PaperLib.RingTheory.bot_lt_vRingStarOperation_intProdInt`,
  `PaperLib.RingTheory.tRingStarOperation_lt_vRingStarOperation_intProdInt`: separation witnesses
  on `ZMod 4` and `ℤ × ℤ`.

## References

- J. A. Huckaba, *Commutative Rings with Zero Divisors*, Marcel Dekker, 1988.
- J. A. Huckaba and I. J. Papick, *When the dual of an ideal is a ring*, Manuscripta Math.
  **37** (1982), 67–85.
- M. Fontana and K. A. Loper, *Nagata rings, Kronecker function rings, and related semistar
  operations*, Comm. Algebra **31** (2003), 4775–4805.
- R. Gilmer, *Multiplicative Ideal Theory*, Marcel Dekker, 1972.
* Parviz Sahandi, *Minimal Prime Ideals and Semistar Operations*, arXiv:0809.1307 (2008) (source
  licensed under CC-PDDC).
-/

public section

open scoped nonZeroDivisors Pointwise

namespace PaperLib.RingTheory

/-! ### Bundled semistar operations on rings with zero divisors -/

/-- A bundled semistar operation on a commutative ring $R$ with total quotient ring $K$
(possibly with zero divisors) is a closure operator on `Submodule R K` satisfying
`x • s E ≤ s (x • E)` for all `x : K` and commuting with scaling by units `u : Kˣ`. -/
structure RingStarOperation (R K : Type*) [CommRing R] [CommRing K] [Algebra R K]
    [IsFractionRing R K] extends ClosureOperator (Submodule R K) where
  /-- Scaling by any `x : K` satisfies `x • s E ≤ s (x • E)`. -/
  smul_le' : ∀ (x : K) (E : Submodule R K), x • toClosureOperator E ≤ toClosureOperator (x • E)
  /-- Scaling by a unit `u : Kˣ` commutes with the closure operator. -/
  map_smul_of_isUnit' : ∀ (u : Kˣ) (E : Submodule R K),
    toClosureOperator ((u : K) • E) = (u : K) • toClosureOperator E

namespace RingStarOperation

section Calculus

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] [IsFractionRing R K]

/-- Function coercion from a `RingStarOperation` to a self-map on `Submodule R K`. -/
@[macro_inline] instance instFunLike :
    FunLike (RingStarOperation R K) (Submodule R K) (Submodule R K) where
  coe s := s.toClosureOperator
  coe_injective := by rintro ⟨c₁, _, _⟩ ⟨c₂, _, _⟩ h; congr; exact DFunLike.coe_injective h

/-- Order-preserving map class instance for `PaperLib.RingTheory.RingStarOperation`. -/
instance instOrderHomClass :
    OrderHomClass (RingStarOperation R K) (Submodule R K) (Submodule R K) where
  map_rel s _ _ h := s.toClosureOperator.monotone h

/-- Coercing the underlying closure operator of `s` agrees with coercing `s` directly. -/
@[simp, grind =] theorem coe_toClosureOperator (s : RingStarOperation R K) :
    (s.toClosureOperator : Submodule R K → Submodule R K) = s := by rfl

/-- Two `RingStarOperation`s are equal if they agree on every `R`-submodule of `K`. -/
@[ext] theorem ext {s₁ s₂ : RingStarOperation R K} (h : ∀ E, s₁ E = s₂ E) : s₁ = s₂ :=
  DFunLike.ext s₁ s₂ h

/-- Every `RingStarOperation` is inflationary: `E ≤ s E`. -/
theorem le_self (s : RingStarOperation R K) (E : Submodule R K) : E ≤ s E :=
  s.toClosureOperator.le_closure E

/-- Every `RingStarOperation` is monotone on `Submodule R K`. -/
theorem mono (s : RingStarOperation R K) : Monotone s := s.toClosureOperator.monotone

/-- Every `RingStarOperation` is idempotent: `s (s E) = s E`. -/
@[simp, grind =] theorem idempotent (s : RingStarOperation R K) (E : Submodule R K) :
    s (s E) = s E := s.toClosureOperator.idempotent E

/-- Scaling by any `x : K` satisfies `x • s E ≤ s (x • E)`. -/
theorem smul_le (s : RingStarOperation R K) (x : K) (E : Submodule R K) :
    x • s E ≤ s (x • E) := s.smul_le' x E

/-- Scaling by a unit `u : Kˣ` commutes with `s`. -/
@[simp, grind =] theorem map_smul_of_isUnit (s : RingStarOperation R K) (u : Kˣ)
    (E : Submodule R K) : s ((u : K) • E) = (u : K) • s E := s.map_smul_of_isUnit' u E

/-- Scaling by a regular element `x ∈ K⁰` commutes with `s`. -/
@[simp, grind =] theorem map_smul_of_mem_nonZeroDivisors (s : RingStarOperation R K) {x : K}
    (hx : x ∈ K⁰) (E : Submodule R K) : s (x • E) = x • s E := by
  have hu : IsUnit x := (IsFractionRing.nonZeroDivisors_eq_isUnit R K).le hx
  simpa only [IsUnit.unit_spec] using s.map_smul_of_isUnit hu.unit E

/-- Pointwise partial order on `RingStarOperation R K`: `s₁ ≤ s₂` iff `∀ E, s₁ E ≤ s₂ E`. -/
instance instPartialOrder : PartialOrder (RingStarOperation R K) :=
  PartialOrder.lift (⇑·) DFunLike.coe_injective

/-- Definitional characterization of the pointwise partial order on `RingStarOperation R K`. -/
theorem le_def {s₁ s₂ : RingStarOperation R K} : s₁ ≤ s₂ ↔ ∀ E, s₁ E ≤ s₂ E := Iff.rfl

variable (s : RingStarOperation R K)

/-- Left star-absorption for submodule multiplication: `s (s E * F) = s (E * F)`. -/
theorem map_mul_left (E F : Submodule R K) : s (s E * F) = s (E * F) := by
  refine le_antisymm ?_ (s.mono (mul_le_mul' (s.le_self E) le_rfl))
  rw [← s.idempotent (E * F)]
  refine s.mono (Submodule.mul_le.mpr fun a ha b hb ↦ ?_)
  have hb_smul : b • E ≤ E * F := by
    rintro _ ⟨e, he, rfl⟩
    change b * e ∈ E * F
    rw [mul_comm b e]
    exact Submodule.mul_mem_mul he hb
  have hba : b • a ∈ s (E * F) :=
    ((s.smul_le b E).trans (s.mono hb_smul)) (Submodule.smul_mem_pointwise_smul a b (s E) ha)
  change b * a ∈ s (E * F) at hba
  rwa [mul_comm b a] at hba

/-- Right star-absorption for submodule multiplication: `s (E * s F) = s (E * F)`. -/
theorem map_mul_right (E F : Submodule R K) : s (E * s F) = s (E * F) := by
  have hcomm : ∀ A B : Submodule R K, A * B = B * A :=
    fun _ _ ↦ Submodule.mul_comm_of_commute fun _ _ _ _ ↦ mul_comm _ _
  rw [hcomm E (s F), s.map_mul_left, hcomm F E]

/-- Two-sided star-absorption for submodule multiplication: `s (s E * s F) = s (E * F)`. -/
theorem map_mul (E F : Submodule R K) : s (s E * s F) = s (E * F) := by
  rw [s.map_mul_left, s.map_mul_right]

/-- Left star-absorption for submodule suprema: `s (s E ⊔ F) = s (E ⊔ F)`. -/
theorem map_sup_left (E F : Submodule R K) : s (s E ⊔ F) = s (E ⊔ F) :=
  s.toClosureOperator.closure_sup_closure_left E F

/-- Right star-absorption for submodule suprema: `s (E ⊔ s F) = s (E ⊔ F)`. -/
theorem map_sup_right (E F : Submodule R K) : s (E ⊔ s F) = s (E ⊔ F) :=
  s.toClosureOperator.closure_sup_closure_right E F

/-- Two-sided star-absorption for submodule suprema: `s (s E ⊔ s F) = s (E ⊔ F)`. -/
theorem map_sup (E F : Submodule R K) : s (s E ⊔ s F) = s (E ⊔ F) :=
  s.toClosureOperator.closure_sup_closure E F

/-- Left star-absorption for submodule addition: `s (s E + F) = s (E + F)`. -/
theorem map_add_left (E F : Submodule R K) : s (s E + F) = s (E + F) :=
  s.map_sup_left E F

/-- Right star-absorption for submodule addition: `s (E + s F) = s (E + F)`. -/
theorem map_add_right (E F : Submodule R K) : s (E + s F) = s (E + F) :=
  s.map_sup_right E F

/-- Two-sided star-absorption for submodule addition: `s (s E + s F) = s (E + F)`. -/
theorem map_add (E F : Submodule R K) : s (s E + s F) = s (E + F) :=
  s.map_sup E F

/-- Star closure of a binary intersection is contained in the intersection of star closures. -/
theorem map_inf_le (E F : Submodule R K) : s (E ⊓ F) ≤ s E ⊓ s F :=
  s.toClosureOperator.closure_inf_le E F

/-- The intersection of two star-closed submodules is star-closed. -/
theorem isClosed_inf {E F : Submodule R K} (hE : s E = E) (hF : s F = F) :
    s (E ⊓ F) = E ⊓ F :=
  le_antisymm ((s.map_inf_le E F).trans_eq (by rw [hE, hF])) (s.le_self (E ⊓ F))

end Calculus

end RingStarOperation

section BottomOperation

variable (R K : Type*) [CommRing R] [CommRing K] [Algebra R K] [IsFractionRing R K]

/-- The trivial ($d$-) semistar operation sending every `R`-submodule of `K` to itself. -/
@[expose] def dRingStarOperation : RingStarOperation R K where
  toClosureOperator := ClosureOperator.id (Submodule R K)
  smul_le' _ _ := le_rfl
  map_smul_of_isUnit' _ _ := rfl

/-- Function-level unfolding of `PaperLib.RingTheory.dRingStarOperation` as the identity map. -/
theorem dRingStarOperation_def :
    (dRingStarOperation R K : Submodule R K → Submodule R K) = id := by rfl

/-- Applying `dRingStarOperation R K` to a submodule `E` returns `E`. -/
@[simp, grind =] theorem dRingStarOperation_apply (E : Submodule R K) :
    dRingStarOperation R K E = E := by rfl

end BottomOperation

namespace RingStarOperation

section OrderBot

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] [IsFractionRing R K]

/-- The identity operation `dRingStarOperation` is the bottom element `⊥`. -/
instance instOrderBot : OrderBot (RingStarOperation R K) where
  bot := dRingStarOperation R K
  bot_le s E := s.le_self E

/-- The bottom element `⊥` is definitionally `dRingStarOperation R K`. -/
theorem bot_eq_dRingStarOperation : (⊥ : RingStarOperation R K) = dRingStarOperation R K := by rfl

/-- Applying the bottom operation `⊥` to a submodule `E` returns `E`. -/
@[simp, grind =] theorem bot_apply (E : Submodule R K) : (⊥ : RingStarOperation R K) E = E := by
  rfl

/-- Default semistar operation on `Submodule R K`, given by `⊥ = dRingStarOperation R K`. -/
instance instInhabited : Inhabited (RingStarOperation R K) where default := ⊥

end OrderBot

end RingStarOperation

/-! ### Residual dual and divisorial $v$-operation for rings with zero divisors -/

section Divisorial

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] [IsFractionRing R K]

/-- The residual dual `(1 :_K E) = { x : K | ∀ y ∈ E, x * y ∈ 1 }` of an `R`-submodule `E`
of the total quotient ring `K`. -/
@[expose] def ringColon (E : Submodule R K) : Submodule R K where
  carrier := { x : K | ∀ y ∈ E, x * y ∈ (1 : Submodule R K) }
  zero_mem' _ _ := by rw [zero_mul]; exact (1 : Submodule R K).zero_mem
  add_mem' ha hb y hy := by rw [add_mul]; exact (1 : Submodule R K).add_mem (ha y hy) (hb y hy)
  smul_mem' r x hx y hy := by
    rw [smul_mul_assoc]; exact (1 : Submodule R K).smul_mem r (hx y hy)

omit [IsFractionRing R K] in
/-- Membership characterization for `PaperLib.RingTheory.ringColon`. -/
@[grind =] theorem mem_ringColon_iff {E : Submodule R K} {x : K} :
    x ∈ ringColon E ↔ ∀ y ∈ E, x * y ∈ (1 : Submodule R K) := Iff.rfl

omit [IsFractionRing R K] in
/-- Every submodule `E` is contained in its double residual dual `ringColon (ringColon E)`. -/
theorem le_ringColon_ringColon (E : Submodule R K) : E ≤ ringColon (ringColon E) :=
  fun x hx y hy ↦ by rw [mul_comm]; exact (mem_ringColon_iff.mp hy) x hx

omit [IsFractionRing R K] in
/-- Residual dualization `E ↦ ringColon E` is antitone on `Submodule R K`. -/
theorem ringColon_antitone : Antitone (ringColon (R := R) (K := K)) :=
  fun _ _ h _ hx y hy ↦ hx y (h hy)

omit [IsFractionRing R K] in
/-- Triple residual dualization stabilizes: `ringColon (ringColon (ringColon E)) = ringColon E`. -/
@[simp, grind =] theorem ringColon_ringColon_ringColon (E : Submodule R K) :
    ringColon (ringColon (ringColon E)) = ringColon E :=
  le_antisymm (ringColon_antitone (le_ringColon_ringColon E))
    (le_ringColon_ringColon (ringColon E))

omit [IsFractionRing R K] in
/-- Scaling by any `x : K` satisfies `x • ringColon (ringColon E) ≤ ringColon (ringColon (x • E))`.
-/
theorem smul_ringColon_ringColon_le (x : K) (E : Submodule R K) :
    x • ringColon (ringColon E) ≤ ringColon (ringColon (x • E)) := by
  rintro _ ⟨a, ha, rfl⟩
  rw [mem_ringColon_iff]
  intro y hy
  have hxy : x * y ∈ ringColon E := by
    rw [mem_ringColon_iff]
    intro e he
    have hxe : x • e ∈ x • E := Submodule.smul_mem_pointwise_smul e x E he
    rw [smul_eq_mul] at hxe
    simpa only [mul_assoc, mul_comm x y] using mem_ringColon_iff.mp hy (x * e) hxe
  change (x * a) * y ∈ (1 : Submodule R K)
  simpa only [mul_assoc, mul_comm x a] using mem_ringColon_iff.mp ha (x * y) hxy

omit [IsFractionRing R K] in
/-- Scaling by a unit `u : Kˣ` commutes with double residual dualization. -/
theorem ringColon_ringColon_smul_of_isUnit (u : Kˣ) (E : Submodule R K) :
    ringColon (ringColon ((u : K) • E)) = (u : K) • ringColon (ringColon E) := by
  refine le_antisymm ?_ (smul_ringColon_ringColon_le (u : K) E)
  have hinv := smul_ringColon_ringColon_le ((u⁻¹ : Kˣ) : K) ((u : K) • E)
  rw [← mul_smul, Units.inv_mul, one_smul] at hinv
  have hmul := smul_mono_right (u : K) hinv
  rwa [← mul_smul, Units.mul_inv, one_smul] at hmul

variable (R K) in
/-- The divisorial ($v$-) semistar operation on `Submodule R K` sending `E` to
`ringColon (ringColon E)`. -/
@[expose] noncomputable def vRingStarOperation : RingStarOperation R K where
  toClosureOperator := ClosureOperator.mk' (fun E ↦ ringColon (ringColon E))
    (fun _ _ h ↦ ringColon_antitone (ringColon_antitone h)) le_ringColon_ringColon
    (fun E ↦ by rw [ringColon_ringColon_ringColon])
  smul_le' := smul_ringColon_ringColon_le
  map_smul_of_isUnit' := ringColon_ringColon_smul_of_isUnit

variable (R K) in
/-- Function-level unfolding of `PaperLib.RingTheory.vRingStarOperation` as
`E ↦ ringColon (ringColon E)`. -/
theorem vRingStarOperation_def :
    (vRingStarOperation R K : Submodule R K → Submodule R K) =
      fun E ↦ ringColon (ringColon E) := by rfl

/-- Applying `vRingStarOperation R K` to `E` yields `ringColon (ringColon E)`. -/
@[simp, grind =] theorem vRingStarOperation_apply (E : Submodule R K) :
    vRingStarOperation R K E = ringColon (ringColon E) := by rfl

end Divisorial

/-! ### Finitary companion, $t$-operation, quasi-ideals, and minimal primes -/

namespace RingStarOperation

section Finitary

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] [IsFractionRing R K]

private noncomputable def finitaryRaw (s : RingStarOperation R K) (E : Submodule R K) :
    Submodule R K :=
  ⨆ F : {F : Submodule R K // F ≤ E ∧ F.FG}, s F.val

private lemma mem_finitaryRaw_iff {s : RingStarOperation R K} {E : Submodule R K} {x : K} :
    x ∈ finitaryRaw s E ↔ ∃ F : Submodule R K, F ≤ E ∧ F.FG ∧ x ∈ s F := by
  have : Nonempty {F : Submodule R K // F ≤ E ∧ F.FG} := ⟨⟨⊥, bot_le, Submodule.fg_bot⟩⟩
  have hdir : Directed (· ≤ ·)
      (fun F : {F : Submodule R K // F ≤ E ∧ F.FG} ↦ s F.val) := by
    rintro ⟨F₁, hF₁E, hFG₁⟩ ⟨F₂, hF₂E, hFG₂⟩
    exact ⟨⟨F₁ ⊔ F₂, sup_le hF₁E hF₂E, hFG₁.sup hFG₂⟩,
      s.mono le_sup_left, s.mono le_sup_right⟩
  rw [finitaryRaw, Submodule.mem_iSup_of_directed _ hdir]
  exact ⟨fun ⟨F, hx⟩ ↦ ⟨F.val, F.property.1, F.property.2, hx⟩, fun ⟨F, hFE, hFG, hx⟩ ↦ ⟨⟨F, hFE,
    hFG⟩, hx⟩⟩

private lemma le_finitaryRaw (s : RingStarOperation R K) (E : Submodule R K) :
    E ≤ finitaryRaw s E := fun x hx ↦
  mem_finitaryRaw_iff.mpr ⟨Submodule.span R {x}, Submodule.span_le.mpr (by simpa),
    Submodule.fg_span_singleton x, s.le_self _ (Submodule.mem_span_singleton_self x)⟩

omit [IsFractionRing R K] in
private lemma fg_finset_sup {α : Type*} (T : Finset α) (f : α → Submodule R K)
    (hf : ∀ a ∈ T, (f a).FG) : (T.sup f).FG := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact Submodule.fg_bot
  | insert a T _ ih =>
    rw [Finset.sup_insert]
    exact (hf a (Finset.mem_insert_self a T)).sup
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma smul_finitaryRaw_le (s : RingStarOperation R K) (x : K) (E : Submodule R K) :
    x • finitaryRaw s E ≤ finitaryRaw s (x • E) := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨F, hFE, hFG, hyF⟩ := mem_finitaryRaw_iff.mp hy
  refine mem_finitaryRaw_iff.mpr ⟨x • F, smul_mono_right x hFE, ?_, ?_⟩
  · rw [Submodule.pointwise_smul_def]; exact hFG.map _
  · exact s.smul_le x F (Submodule.smul_mem_pointwise_smul y x (s F) hyF)

/-- The *finitary companion* of `s : RingStarOperation R K`, sending `E` to the supremum of
`s F` over all finitely generated `R`-submodules `F ≤ E`. -/
noncomputable def finitary (s : RingStarOperation R K) : RingStarOperation R K where
  toClosureOperator := ClosureOperator.mk' (finitaryRaw s)
    (fun _ _ hE _ hx ↦ let ⟨F, hFE, hFG, hxF⟩ := mem_finitaryRaw_iff.mp hx
      mem_finitaryRaw_iff.mpr ⟨F, hFE.trans hE, hFG, hxF⟩)
    (le_finitaryRaw s)
    (fun E x hx ↦ by
      classical
      obtain ⟨F, hFE, ⟨T, hT⟩, hxF⟩ := mem_finitaryRaw_iff.mp hx
      have hmem : ∀ t : T, ∃ L : Submodule R K, L ≤ E ∧ L.FG ∧ (t : K) ∈ s L := fun t ↦
        mem_finitaryRaw_iff.mp (hFE (by rw [← hT]; exact Submodule.subset_span t.property))
      choose L hLE hLFG htL using hmem
      let L₀ : Submodule R K := T.attach.sup L
      have hFL₀ : F ≤ s L₀ := by
        rw [← hT, Submodule.span_le]
        exact fun y hy ↦ s.mono (Finset.le_sup (f := L) (Finset.mem_attach T ⟨y, hy⟩)) (htL ⟨y, hy⟩)
      exact mem_finitaryRaw_iff.mpr ⟨L₀, Finset.sup_le fun t _ ↦ hLE t,
        fg_finset_sup T.attach L fun t _ ↦ hLFG t, s.idempotent L₀ ▸ s.mono hFL₀ hxF⟩)
  smul_le' := smul_finitaryRaw_le s
  map_smul_of_isUnit' u E := by
    refine le_antisymm ?_ (smul_finitaryRaw_le s (u : K) E)
    have hinv := smul_finitaryRaw_le s ((u⁻¹ : Kˣ) : K) ((u : K) • E)
    rw [← mul_smul, Units.inv_mul, one_smul] at hinv
    have hmul := smul_mono_right (u : K) hinv
    rwa [← mul_smul, Units.mul_inv, one_smul] at hmul

/-- Membership characterization for the finitary companion `s.finitary`. -/
theorem mem_finitary_iff {s : RingStarOperation R K} {E : Submodule R K} {x : K} :
    x ∈ s.finitary E ↔ ∃ F : Submodule R K, F ≤ E ∧ F.FG ∧ x ∈ s F :=
  mem_finitaryRaw_iff

/-- The finitary companion `s.finitary` is bounded above by `s`. -/
theorem finitary_le (s : RingStarOperation R K) : s.finitary ≤ s := fun _ _ hx ↦
  let ⟨_, hFE, _, hxF⟩ := mem_finitary_iff.mp hx; s.mono hFE hxF

/-- On any finitely generated `R`-submodule `E`, `s.finitary E` coincides with `s E`. -/
theorem finitary_apply_of_fg (s : RingStarOperation R K) {E : Submodule R K} (hE : E.FG) :
    s.finitary E = s E :=
  le_antisymm (s.finitary_le E) fun _ hx ↦ mem_finitary_iff.mpr ⟨E, le_rfl, hE, hx⟩

/-- Forming the finitary companion is idempotent: `s.finitary.finitary = s.finitary`. -/
@[simp, grind =] theorem finitary_finitary (s : RingStarOperation R K) :
    s.finitary.finitary = s.finitary := by
  ext E x
  refine ⟨fun hx ↦ s.finitary.finitary_le E hx, fun hx ↦ ?_⟩
  obtain ⟨F, hFE, hFG, hxF⟩ := mem_finitary_iff.mp hx
  exact mem_finitary_iff.mpr ⟨F, hFE, hFG, by rwa [s.finitary_apply_of_fg hFG]⟩

/-- The finitary-companion operator `s ↦ s.finitary` is monotone. -/
theorem finitary_mono : Monotone (finitary (R := R) (K := K)) := fun _ _ hs _ _ hx ↦
  let ⟨F, hFE, hFG, hxF⟩ := mem_finitary_iff.mp hx
  mem_finitary_iff.mpr ⟨F, hFE, hFG, hs F hxF⟩

/-- A `RingStarOperation` `s` is *finitary* (or *of finite type*) if `s.finitary = s`. -/
@[expose] def IsFinitary (s : RingStarOperation R K) : Prop := s.finitary = s

/-- Definitional unfolding of `RingStarOperation.IsFinitary`. -/
theorem isFinitary_def (s : RingStarOperation R K) : s.IsFinitary ↔ s.finitary = s := Iff.rfl

/-- Simp characterization of `RingStarOperation.IsFinitary`: `s.IsFinitary ↔ s.finitary = s`. -/
@[simp, grind =] theorem isFinitary_iff {s : RingStarOperation R K} :
    s.IsFinitary ↔ s.finitary = s := Iff.rfl

/-- Every finitary companion `s.finitary` is finitary. -/
theorem isFinitary_finitary (s : RingStarOperation R K) : s.finitary.IsFinitary := by simp

/-- The identity operation `⊥ = dRingStarOperation R K` is finitary. -/
theorem isFinitary_bot : (⊥ : RingStarOperation R K).IsFinitary := by
  rw [isFinitary_iff]; ext E : 1
  exact le_antisymm
    ((⊥ : RingStarOperation R K).finitary_le E) ((⊥ : RingStarOperation R K).finitary.le_self E)

/-- A finitary `RingStarOperation` commutes with nonempty directed suprema of submodules. -/
theorem iSup_apply_of_directed {s : RingStarOperation R K} (hs : s.IsFinitary) {ι : Sort*}
    [Nonempty ι] {E : ι → Submodule R K} (hE : Directed (· ≤ ·) E) :
    s (⨆ i, E i) = ⨆ i, s (E i) := by
  classical
  refine le_antisymm ?_ (iSup_le fun i ↦ s.mono (le_iSup E i))
  intro x hx
  rw [← isFinitary_iff.mp hs] at hx
  obtain ⟨F, hFE, ⟨T, hT⟩, hxF⟩ := mem_finitary_iff.mp hx
  have hsub : ∀ T : Finset K, (T : Set K) ⊆ ↑(⨆ i, E i) →
      ∃ i₀ : ι, Submodule.span R (T : Set K) ≤ E i₀ := by
    intro T hTsub
    induction T using Finset.induction_on with
    | empty => obtain ⟨i₀⟩ := ‹Nonempty ι›; exact ⟨i₀, by simp⟩
    | insert t T _ ih =>
      obtain ⟨i₁, hi₁⟩ := ih fun _ hx ↦ hTsub (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
      obtain ⟨i₂, hi₂⟩ := (Submodule.mem_iSup_of_directed E hE).mp
        (hTsub (Finset.mem_coe.mpr (Finset.mem_insert_self t T)))
      obtain ⟨i₀, h₁, h₂⟩ := hE i₁ i₂
      refine ⟨i₀, Submodule.span_le.mpr fun y hy ↦ ?_⟩
      rw [Finset.mem_coe, Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact h₂ hi₂
      · exact h₁ (hi₁ (Submodule.subset_span hy))
  obtain ⟨i₀, hi₀⟩ := hsub T (Submodule.span_le.mp (hT ▸ hFE))
  exact Submodule.mem_iSup_of_mem i₀ (s.mono (hT ▸ hi₀) hxF)

end Finitary

end RingStarOperation

section TOperation

variable (R K : Type*) [CommRing R] [CommRing K] [Algebra R K] [IsFractionRing R K]

/-- The *$t$-operation* on `Submodule R K` is the finitary companion
`(vRingStarOperation R K).finitary`. -/
noncomputable def tRingStarOperation : RingStarOperation R K :=
  (vRingStarOperation R K).finitary

/-- Definitional unfolding of `PaperLib.RingTheory.tRingStarOperation`. -/
theorem tRingStarOperation_def :
    tRingStarOperation R K = (vRingStarOperation R K).finitary := by rfl

/-- The $t$-operation `tRingStarOperation R K` is finitary. -/
theorem isFinitary_tRingStarOperation : (tRingStarOperation R K).IsFinitary :=
  (vRingStarOperation R K).isFinitary_finitary

end TOperation

namespace RingStarOperation

section QuasiIdeal

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] [IsFractionRing R K]

/-- The *ideal closure* `I^* ∩ R` induced by a `RingStarOperation` `s` on an ideal
`I : Ideal R`. -/
@[expose] noncomputable def idealClosure (s : RingStarOperation R K) (I : Ideal R) : Ideal R :=
  (s (IsLocalization.coeSubmodule K I)).comap (Algebra.linearMap R K)

/-- Definitional unfolding of `RingStarOperation.idealClosure`. -/
theorem idealClosure_def (s : RingStarOperation R K) (I : Ideal R) :
    s.idealClosure I = (s (IsLocalization.coeSubmodule K I)).comap (Algebra.linearMap R K) := by
  rfl

/-- Membership characterization for `s.idealClosure I`: `r ∈ s.idealClosure I` iff
`algebraMap R K r ∈ s (coeSubmodule K I)`. -/
@[simp, grind =] theorem mem_idealClosure_iff {s : RingStarOperation R K} {I : Ideal R} {r : R} :
    r ∈ s.idealClosure I ↔ algebraMap R K r ∈ s (IsLocalization.coeSubmodule K I) :=
  Iff.rfl

/-- Every ideal `I` is contained in its ideal closure `s.idealClosure I`. -/
theorem le_idealClosure (s : RingStarOperation R K) (I : Ideal R) : I ≤ s.idealClosure I :=
  fun _ hr ↦ s.le_self _ ((IsLocalization.mem_coeSubmodule K I).mpr ⟨_, hr, rfl⟩)

/-- Ideal closure `I ↦ s.idealClosure I` is monotone on `Ideal R`. -/
theorem idealClosure_mono (s : RingStarOperation R K) : Monotone s.idealClosure :=
  fun _ _ h _ hr ↦ s.mono (IsLocalization.coeSubmodule_mono K h) hr

private lemma coeSubmodule_idealClosure_le (s : RingStarOperation R K) (I : Ideal R) :
    IsLocalization.coeSubmodule K (s.idealClosure I) ≤ s (IsLocalization.coeSubmodule K I) := by
  rintro _ ⟨r, hr, rfl⟩; exact hr

/-- Ideal closure is idempotent: `s.idealClosure (s.idealClosure I) = s.idealClosure I`. -/
@[simp, grind =] theorem idealClosure_idealClosure (s : RingStarOperation R K) (I : Ideal R) :
    s.idealClosure (s.idealClosure I) = s.idealClosure I := by
  refine le_antisymm ?_ (s.le_idealClosure _)
  intro r hr
  rw [mem_idealClosure_iff] at hr ⊢
  exact (s.mono (coeSubmodule_idealClosure_le s I)).trans_eq (s.idempotent _) hr

/-- An ideal `I : Ideal R` is a *quasi-`s`-ideal* if `s.idealClosure I = I` (`I^* ∩ R = I`). -/
@[expose] def IsQuasiIdeal (s : RingStarOperation R K) (I : Ideal R) : Prop := s.idealClosure I = I

/-- Definitional unfolding of `RingStarOperation.IsQuasiIdeal`. -/
theorem isQuasiIdeal_def (s : RingStarOperation R K) (I : Ideal R) :
    s.IsQuasiIdeal I ↔ s.idealClosure I = I := Iff.rfl

/-- Simp characterization of `RingStarOperation.IsQuasiIdeal`:
`s.IsQuasiIdeal I ↔ s.idealClosure I = I`. -/
@[simp, grind =] theorem isQuasiIdeal_iff {s : RingStarOperation R K} {I : Ideal R} :
    s.IsQuasiIdeal I ↔ s.idealClosure I = I := Iff.rfl

/-- Every ideal closure `s.idealClosure I` is a quasi-`s`-ideal. -/
theorem isQuasiIdeal_idealClosure (s : RingStarOperation R K) (I : Ideal R) :
    s.IsQuasiIdeal (s.idealClosure I) :=
  s.idealClosure_idealClosure I

/-- The unit ideal `⊤ : Ideal R` is always a quasi-`s`-ideal. -/
theorem isQuasiIdeal_top (s : RingStarOperation R K) : s.IsQuasiIdeal ⊤ :=
  top_le_iff.mp (s.le_idealClosure ⊤)

/-- Arbitrary intersections (`sInf`) of quasi-`s`-ideals are quasi-`s`-ideals. -/
theorem IsQuasiIdeal.sInf {s : RingStarOperation R K} {𝒮 : Set (Ideal R)}
    (h : ∀ I ∈ 𝒮, s.IsQuasiIdeal I) : s.IsQuasiIdeal (sInf 𝒮) := by
  rw [isQuasiIdeal_iff]
  refine le_antisymm (le_sInf fun I hI ↦ ?_) (s.le_idealClosure _)
  exact (s.idealClosure_mono (sInf_le hI)).trans_eq (isQuasiIdeal_iff.mp (h I hI))

/-- Binary intersections of quasi-`s`-ideals are quasi-`s`-ideals. -/
theorem IsQuasiIdeal.inf {s : RingStarOperation R K} {I J : Ideal R}
    (hI : s.IsQuasiIdeal I) (hJ : s.IsQuasiIdeal J) : s.IsQuasiIdeal (I ⊓ J) := by
  rw [← sInf_pair]
  exact IsQuasiIdeal.sInf (by rintro K (rfl | rfl) <;> assumption)

/-- For a finitary `RingStarOperation` `s`, nonempty directed suprema of quasi-`s`-ideals are
quasi-`s`-ideals. -/
theorem IsQuasiIdeal.iSup_of_directed {s : RingStarOperation R K} (hs : s.IsFinitary)
    {ι : Sort*} [Nonempty ι] {I : ι → Ideal R} (hI : Directed (· ≤ ·) I)
    (hq : ∀ i, s.IsQuasiIdeal (I i)) : s.IsQuasiIdeal (⨆ i, I i) := by
  rw [isQuasiIdeal_iff]
  refine le_antisymm ?_ (s.le_idealClosure _)
  have hcoe : IsLocalization.coeSubmodule K (⨆ i, I i) =
      ⨆ i, IsLocalization.coeSubmodule K (I i) := Submodule.map_iSup (Algebra.linearMap R K) I
  have hdir_coe : Directed (· ≤ ·) (fun i ↦ IsLocalization.coeSubmodule K (I i)) :=
    fun i j ↦ (hI i j).imp fun k ⟨hik, hjk⟩ ↦
      ⟨IsLocalization.coeSubmodule_mono K hik, IsLocalization.coeSubmodule_mono K hjk⟩
  have hdir_s : Directed (· ≤ ·) (fun i ↦ s (IsLocalization.coeSubmodule K (I i))) :=
    fun i j ↦ (hdir_coe i j).imp fun k ⟨hik, hjk⟩ ↦ ⟨s.mono hik, s.mono hjk⟩
  intro r hr
  rw [mem_idealClosure_iff, hcoe, s.iSup_apply_of_directed hs hdir_coe,
    Submodule.mem_iSup_of_directed _ hdir_s] at hr
  obtain ⟨i, hi⟩ := hr
  exact Submodule.mem_iSup_of_mem i (by rwa [← isQuasiIdeal_iff.mp (hq i), mem_idealClosure_iff])

/-- An `R`-submodule `E` of `K` is *`s`-finite* (`s.IsStarFinite E`) if `s E = s F` for some
finitely generated `R`-submodule `F` of `K`. -/
@[expose] def IsStarFinite (s : RingStarOperation R K) (E : Submodule R K) : Prop :=
  ∃ F : Submodule R K, F.FG ∧ s E = s F

/-- Definitional unfolding of `RingStarOperation.IsStarFinite`. -/
theorem isStarFinite_def (s : RingStarOperation R K) (E : Submodule R K) :
    s.IsStarFinite E ↔ ∃ F : Submodule R K, F.FG ∧ s E = s F := Iff.rfl

omit [IsFractionRing R K] in
private lemma exists_ideal_fg_le_coeSubmodule_eq {I : Ideal R} {F : Submodule R K}
    (hFE : F ≤ IsLocalization.coeSubmodule K I) (hFG : F.FG) :
    ∃ J : Ideal R, J.FG ∧ J ≤ I ∧ IsLocalization.coeSubmodule K J = F := by
  classical
  obtain ⟨T, hT⟩ := hFG
  have hmem : ∀ t : T, ∃ r : R, r ∈ I ∧ algebraMap R K r = (t : K) := fun t ↦
    (IsLocalization.mem_coeSubmodule K I).mp
      (hFE (by rw [← hT]; exact Submodule.subset_span t.property))
  choose g hgI hgmap using hmem
  let S : Finset R := T.attach.image g
  refine ⟨Ideal.span (S : Set R), ⟨S, rfl⟩, Ideal.span_le.mpr ?_, ?_⟩
  · rintro r hr
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr)
    exact hgI t
  · rw [IsLocalization.coeSubmodule_span, ← hT]
    congr 1; ext x
    refine ⟨?_, fun hx ↦ ⟨g ⟨x, hx⟩, Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_attach T _)), hgmap ⟨x, hx⟩⟩⟩
    rintro ⟨r, hr, rfl⟩
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr)
    rw [hgmap t]; exact t.property

/-- When `s` is finitary, `E` is `s`-finite if and only if `s E = s F` for some finitely
generated `R`-submodule `F ≤ E`. -/
theorem isStarFinite_iff_exists_fg_le {s : RingStarOperation R K} (hs : s.IsFinitary)
    {E : Submodule R K} :
    s.IsStarFinite E ↔ ∃ F : Submodule R K, F.FG ∧ F ≤ E ∧ s E = s F := by
  classical
  refine ⟨?_, fun ⟨F, hFG, _, hEq⟩ ↦ ⟨F, hFG, hEq⟩⟩
  rintro ⟨G, ⟨T, hT⟩, hEG⟩
  have hmem : ∀ t : T, ∃ L : Submodule R K, L ≤ E ∧ L.FG ∧ (t : K) ∈ s L := fun t ↦ by
    have ht : (t : K) ∈ s.finitary E := by
      rw [isFinitary_iff.mp hs, hEG]
      exact s.le_self G (by rw [← hT]; exact Submodule.subset_span t.property)
    exact mem_finitary_iff.mp ht
  choose L hLE hLFG htL using hmem
  let F : Submodule R K := T.attach.sup L
  have hGF : G ≤ s F := by
    rw [← hT, Submodule.span_le]
    exact fun y hy ↦ s.mono (Finset.le_sup (f := L) (Finset.mem_attach T ⟨y, hy⟩)) (htL ⟨y, hy⟩)
  exact ⟨F, fg_finset_sup T.attach L fun t _ ↦ hLFG t, Finset.sup_le fun t _ ↦ hLE t,
    le_antisymm (hEG ▸ s.idempotent F ▸ s.mono hGF) (s.mono (Finset.sup_le fun t _ ↦ hLE t))⟩

/-- When `s` is finitary, the image `coeSubmodule K I` of an ideal `I : Ideal R` is `s`-finite
if and only if `s (coeSubmodule K I) = s (coeSubmodule K J)` for some finitely generated ideal
`J ≤ I`. -/
theorem isStarFinite_map_iff_exists_ideal_fg_le {s : RingStarOperation R K} (hs : s.IsFinitary)
    {I : Ideal R} :
    s.IsStarFinite (IsLocalization.coeSubmodule K I) ↔
      ∃ J : Ideal R, J.FG ∧ J ≤ I ∧
        s (IsLocalization.coeSubmodule K I) = s (IsLocalization.coeSubmodule K J) := by
  refine ⟨?_, fun ⟨J, hJFG, _, hEq⟩ ↦ ⟨IsLocalization.coeSubmodule K J,
    (IsLocalization.coeSubmodule_fg K (IsFractionRing.injective R K) J).mpr hJFG, hEq⟩⟩
  intro hfin
  obtain ⟨F, hFG, hFI, hEq⟩ := (isStarFinite_iff_exists_fg_le hs).mp hfin
  obtain ⟨J, hJFG, hJI, hJF⟩ := exists_ideal_fg_le_coeSubmodule_eq hFI hFG
  exact ⟨J, hJFG, hJI, hJF ▸ hEq⟩

private lemma coeSubmodule_span_singleton_pow_le (s : RingStarOperation R K) {J : Ideal R} {x : R}
    (hx : algebraMap R K x ∈ s (IsLocalization.coeSubmodule K J)) :
    ∀ k : ℕ, IsLocalization.coeSubmodule K (Ideal.span {x ^ k}) ≤
      s (IsLocalization.coeSubmodule K (J ^ k))
  | 0 => by
    rw [pow_zero, Ideal.span_singleton_one, pow_zero, Ideal.one_eq_top,
      IsLocalization.coeSubmodule_top]
    exact s.le_self 1
  | k + 1 => by
    have ih := coeSubmodule_span_singleton_pow_le s hx k
    have hx_le : IsLocalization.coeSubmodule K (Ideal.span {x}) ≤
        s (IsLocalization.coeSubmodule K J) := by
      rw [IsLocalization.coeSubmodule_span_singleton, Submodule.span_le, Set.singleton_subset_iff]
      exact hx
    rw [pow_succ', ← Ideal.span_singleton_mul_span_singleton, IsLocalization.coeSubmodule_mul,
      pow_succ', IsLocalization.coeSubmodule_mul]
    calc
      IsLocalization.coeSubmodule K (Ideal.span {x}) *
          IsLocalization.coeSubmodule K (Ideal.span {x ^ k})
        ≤ s (IsLocalization.coeSubmodule K J) * s (IsLocalization.coeSubmodule K (J ^ k)) :=
          mul_le_mul' hx_le ih
      _ ≤ s (s (IsLocalization.coeSubmodule K J) * s (IsLocalization.coeSubmodule K (J ^ k))) :=
          s.le_self _
      _ = s (IsLocalization.coeSubmodule K J * IsLocalization.coeSubmodule K (J ^ k)) :=
          s.map_mul _ _

/-- **El Baghdadi–Fontana minimal prime lemma for rings with zero divisors**: if `s` is finitary
and `I : Ideal R` is a quasi-`s`-ideal, then every minimal prime ideal `P ∈ I.minimalPrimes` is
also a quasi-`s`-ideal. -/
theorem IsQuasiIdeal.of_mem_minimalPrimes {s : RingStarOperation R K} (hs : s.IsFinitary)
    {I : Ideal R} (hI : s.IsQuasiIdeal I) {P : Ideal R} (hP : P ∈ I.minimalPrimes) :
    s.IsQuasiIdeal P := by
  classical
  have hP_prime : P.IsPrime := hP.isPrime
  rw [isQuasiIdeal_iff]
  refine le_antisymm ?_ (s.le_idealClosure P)
  intro x hx
  rw [mem_idealClosure_iff, ← isFinitary_iff.mp hs] at hx
  obtain ⟨F, hFP, hFFG, hxF⟩ := mem_finitary_iff.mp hx
  obtain ⟨J, ⟨S, hS⟩, hJP, rfl⟩ := exists_ideal_fg_le_coeSubmodule_eq hFP hFFG
  have hmem : ∀ a ∈ S, ∃ u : P.primeCompl, ∃ n : ℕ, (u : R) * a ^ n ∈ I := fun a ha ↦ by
    have hrad := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes
      (A := Localization.AtPrime P) P I hP
    have ha_loc : algebraMap R (Localization.AtPrime P) a ∈
        (I.map (algebraMap R (Localization.AtPrime P))).radical := by
      rw [hrad]; exact Ideal.mem_map_of_mem _ (hJP (hS ▸ Ideal.subset_span ha))
    obtain ⟨n, hn⟩ := ha_loc
    rw [← _root_.map_pow, IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl] at hn
    obtain ⟨m, hm, hma⟩ := hn
    exact ⟨⟨m, hm⟩, n, hma⟩
  choose u n hun using hmem
  let uProd : P.primeCompl := ∏ a ∈ S.attach, u a.val a.property
  let L : Ideal R :=
    { carrier := { r : R | (uProd : R) * r ∈ I }
      zero_mem' := by simp
      add_mem' := fun {r₁ r₂} hr₁ hr₂ ↦ by simpa [mul_add] using I.add_mem hr₁ hr₂
      smul_mem' := fun c {r} hr ↦ by
        simpa [smul_eq_mul, mul_left_comm] using I.mul_mem_left c hr }
  have hJL : J ≤ L.radical := by
    rw [← hS, Ideal.span_le]
    intro a ha
    refine ⟨n a ha, ?_⟩
    change (uProd : R) * a ^ n a ha ∈ I
    have hdvd : (u a ha : R) ∣ (uProd : R) := by
      have hprod : (uProd : R) = ∏ b ∈ S.attach, (u b.val b.property : R) :=
        map_prod P.primeCompl.subtype (fun b : S ↦ u b.val b.property) S.attach
      rw [hprod]
      exact Finset.dvd_prod_of_mem (fun b : S ↦ (u b.val b.property : R)) (Finset.mem_attach S ⟨a,
        ha⟩)
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, mul_assoc, mul_comm q, ← mul_assoc]
    exact I.mul_mem_right q (hun a ha)
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJL ⟨S, hS⟩
  have hPow_le : Ideal.span {(uProd : R)} * J ^ m ≤ I := by
    rw [Ideal.mul_le]
    intro a ha b hb
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    have hbm : (uProd : R) * b ∈ I := hm hb
    simpa only [mul_assoc, mul_left_comm] using I.mul_mem_left c hbm
  have hux : (uProd : R) * x ^ m ∈ s.idealClosure I := by
    rw [mem_idealClosure_iff, _root_.map_mul]
    have hmem_mul : algebraMap R K (uProd : R) * algebraMap R K (x ^ m) ∈
        IsLocalization.coeSubmodule K (Ideal.span {(uProd : R)}) *
          s (IsLocalization.coeSubmodule K (J ^ m)) :=
      Submodule.mul_mem_mul
        ((IsLocalization.mem_coeSubmodule K _).mpr ⟨uProd, Ideal.mem_span_singleton_self _, rfl⟩)
        (coeSubmodule_span_singleton_pow_le s hxF m
          ((IsLocalization.mem_coeSubmodule K _).mpr ⟨x ^ m, Ideal.mem_span_singleton_self _, rfl⟩))
    have hle : IsLocalization.coeSubmodule K (Ideal.span {(uProd : R)}) *
        s (IsLocalization.coeSubmodule K (J ^ m)) ≤ s (IsLocalization.coeSubmodule K I) := by
      calc
        IsLocalization.coeSubmodule K (Ideal.span {(uProd : R)}) *
            s (IsLocalization.coeSubmodule K (J ^ m))
          ≤ s (IsLocalization.coeSubmodule K (Ideal.span {(uProd : R)}) *
              s (IsLocalization.coeSubmodule K (J ^ m))) := s.le_self _
        _ = s (IsLocalization.coeSubmodule K (Ideal.span {(uProd : R)}) *
              IsLocalization.coeSubmodule K (J ^ m)) := s.map_mul_right _ _
        _ = s (IsLocalization.coeSubmodule K (Ideal.span {(uProd : R)} * J ^ m)) := by
            rw [IsLocalization.coeSubmodule_mul]
        _ ≤ s (IsLocalization.coeSubmodule K I) :=
            s.mono (IsLocalization.coeSubmodule_mono K hPow_le)
    exact hle hmem_mul
  rw [isQuasiIdeal_iff.mp hI] at hux
  exact hP_prime.mem_of_pow_mem m ((hP_prime.mem_or_mem (hP.le hux)).resolve_left uProd.property)

end QuasiIdeal

end RingStarOperation

/-! ### Concrete witnesses on rings with zero divisors -/

section ZModFourWitness

/-- `ZMod 4` is not an integral domain (`2 * 2 = 0` with `2 ≠ 0`). -/
theorem not_isDomain_zmodFour : ¬ IsDomain (ZMod 4) := fun h ↦ by
  have hmul : (2 : ZMod 4) * 2 = 0 := by decide
  have hne : (2 : ZMod 4) ≠ 0 := by decide
  exact hne ((mul_eq_zero.mp hmul).elim id id)

/-- Over `ZMod 4`, every regular element is a unit, so `(1 : Submodule (ZMod 4) K) = ⊤` in
`K = FractionRing (ZMod 4)`. -/
theorem one_eq_top_zmodFour :
    (1 : Submodule (ZMod 4) (FractionRing (ZMod 4))) = ⊤ := by
  refine top_le_iff.mp fun x _ ↦ ?_
  obtain ⟨⟨a, d⟩, hx⟩ := IsLocalization.mk'_surjective (ZMod 4)⁰ x
  dsimp only at hx
  subst hx
  have hmem : ∀ z : ZMod 4, (∀ y : ZMod 4, y * z = 0 → y = 0) → ∃ v : ZMod 4, z * v = 1 := by
    decide
  obtain ⟨v, hv⟩ := hmem d.val fun y hy ↦ mem_nonZeroDivisors_iff_right.mp d.property y hy
  refine Submodule.mem_one.mpr ⟨a * v, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, mul_assoc, mul_comm v d.val, hv, mul_one]

/-- In `FractionRing (ZMod 4)`, the divisorial $v$-closure of `⊥` is `⊤`. -/
theorem vRingStarOperation_bot_zmodFour :
    vRingStarOperation (ZMod 4) (FractionRing (ZMod 4)) ⊥ = ⊤ := by
  rw [vRingStarOperation_apply]
  have hbot : ringColon (⊥ : Submodule (ZMod 4) (FractionRing (ZMod 4))) = ⊤ :=
    top_le_iff.mp fun _ _ y hy ↦ by
      rw [(Submodule.mem_bot (ZMod 4)).mp hy, mul_zero]; exact Submodule.zero_mem _
  rw [hbot]
  exact top_le_iff.mp fun _ _ _ _ ↦ one_eq_top_zmodFour.symm ▸ Submodule.mem_top

/-- In `FractionRing (ZMod 4)`, the $t$-closure of `⊥` is `⊤`. -/
theorem tRingStarOperation_bot_zmodFour :
    tRingStarOperation (ZMod 4) (FractionRing (ZMod 4)) ⊥ = ⊤ := by
  rw [tRingStarOperation_def, RingStarOperation.finitary_apply_of_fg _ Submodule.fg_bot]
  exact vRingStarOperation_bot_zmodFour

private lemma one_ne_zero_fractionRing_zmodFour :
    (1 : FractionRing (ZMod 4)) ≠ 0 := by
  intro h
  have h10 : (1 : ZMod 4) = 0 := IsFractionRing.injective (ZMod 4) (FractionRing (ZMod 4))
    (by simpa only [map_one, map_zero] using h)
  exact absurd h10 (by decide)

/-- Strict separation on `ZMod 4`: `⊥ < vRingStarOperation (ZMod 4) (FractionRing (ZMod 4))`. -/
theorem bot_lt_vRingStarOperation_zmodFour :
    (⊥ : RingStarOperation (ZMod 4) (FractionRing (ZMod 4))) <
      vRingStarOperation (ZMod 4) (FractionRing (ZMod 4)) := by
  refine bot_le.lt_of_ne fun h ↦ ?_
  have heq := DFunLike.congr_fun h ⊥
  rw [RingStarOperation.bot_apply, vRingStarOperation_bot_zmodFour] at heq
  have h1 : (1 : FractionRing (ZMod 4)) ∈ (⊥ : Submodule (ZMod 4) (FractionRing (ZMod 4))) :=
    heq ▸ Submodule.mem_top
  exact one_ne_zero_fractionRing_zmodFour ((Submodule.mem_bot (ZMod 4)).mp h1)

/-- Strict separation on `ZMod 4`: `⊥ < tRingStarOperation (ZMod 4) (FractionRing (ZMod 4))`. -/
theorem bot_lt_tRingStarOperation_zmodFour :
    (⊥ : RingStarOperation (ZMod 4) (FractionRing (ZMod 4))) <
      tRingStarOperation (ZMod 4) (FractionRing (ZMod 4)) := by
  refine bot_le.lt_of_ne fun h ↦ ?_
  have heq := DFunLike.congr_fun h ⊥
  rw [RingStarOperation.bot_apply, tRingStarOperation_bot_zmodFour] at heq
  have h1 : (1 : FractionRing (ZMod 4)) ∈ (⊥ : Submodule (ZMod 4) (FractionRing (ZMod 4))) :=
    heq ▸ Submodule.mem_top
  exact one_ne_zero_fractionRing_zmodFour ((Submodule.mem_bot (ZMod 4)).mp h1)

/-- Negative quasi-ideal witness on `ZMod 4`: `⊥` is not a quasi-$v$-ideal. -/
theorem not_isQuasiIdeal_bot_vRingStarOperation_zmodFour :
    ¬ (vRingStarOperation (ZMod 4) (FractionRing (ZMod 4))).IsQuasiIdeal ⊥ := by
  rw [RingStarOperation.isQuasiIdeal_iff]
  intro h
  have h1 : (1 : ZMod 4) ∈ (⊥ : Ideal (ZMod 4)) := by
    rw [← h, RingStarOperation.mem_idealClosure_iff, IsLocalization.coeSubmodule_bot,
      vRingStarOperation_bot_zmodFour]
    exact Submodule.mem_top
  exact absurd (Ideal.mem_bot.mp h1) (by decide)

/-- Concrete nontriviality witness for `RingStarOperation` over `ZMod 4`. -/
instance instNontrivialRingStarOperationZModFour :
    Nontrivial (RingStarOperation (ZMod 4) (FractionRing (ZMod 4))) :=
  ⟨⟨⊥, vRingStarOperation (ZMod 4) (FractionRing (ZMod 4)),
    bot_lt_vRingStarOperation_zmodFour.ne⟩⟩

end ZModFourWitness

section IntProdIntWitness

/-- `ℤ × ℤ` is not an integral domain (`(1, 0) * (0, 1) = (0, 0)`). -/
theorem not_isDomain_intProdInt : ¬ IsDomain (ℤ × ℤ) := fun h ↦ by
  have hmul : ((1, 0) : ℤ × ℤ) * (0, 1) = (0, 0) := by decide
  have h1 : ((1, 0) : ℤ × ℤ) ≠ 0 := by decide
  have h2 : ((0, 1) : ℤ × ℤ) ≠ 0 := by decide
  exact (mul_eq_zero.mp hmul).elim h1 h2

private lemma twoPowPair_mem_nonZeroDivisors (k : ℕ) :
    ((2 : ℤ) ^ k, (1 : ℤ)) ∈ (ℤ × ℤ)⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  rintro ⟨a, b⟩ hab
  have hfst := congrArg Prod.fst hab
  have hsnd := congrArg Prod.snd hab
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_zero, Prod.snd_zero] at hfst hsnd
  have ha : a = 0 := (mul_eq_zero.mp hfst).resolve_left (pow_ne_zero k (by omega))
  have hb : b = 0 := by simpa only [one_mul] using hsnd
  exact Prod.ext ha hb

private lemma threeOnePair_mem_nonZeroDivisors : ((3 : ℤ), (1 : ℤ)) ∈ (ℤ × ℤ)⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  rintro ⟨a, b⟩ hab
  have hfst := congrArg Prod.fst hab
  have hsnd := congrArg Prod.snd hab
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_zero, Prod.snd_zero] at hfst hsnd
  have ha : a = 0 := (mul_eq_zero.mp hfst).resolve_left (by omega)
  have hb : b = 0 := by simpa only [one_mul] using hsnd
  exact Prod.ext ha hb

/-- The dyadic left-coordinate `(ℤ × ℤ)`-submodule `ℤ[1/2] × {0}` inside
`FractionRing (ℤ × ℤ)`. -/
noncomputable def intProdDyadic : Submodule (ℤ × ℤ) (FractionRing (ℤ × ℤ)) :=
  Submodule.span (ℤ × ℤ)
    { x : FractionRing (ℤ × ℤ) |
      ∃ k : ℕ, x * algebraMap (ℤ × ℤ) (FractionRing (ℤ × ℤ)) ((2 : ℤ) ^ k, 1) =
        algebraMap (ℤ × ℤ) (FractionRing (ℤ × ℤ)) (1, 0) }

/-- Definitional unfolding of `PaperLib.RingTheory.intProdDyadic`. -/
theorem intProdDyadic_def :
    intProdDyadic = Submodule.span (ℤ × ℤ)
      { x : FractionRing (ℤ × ℤ) |
        ∃ k : ℕ, x * algebraMap (ℤ × ℤ) (FractionRing (ℤ × ℤ)) ((2 : ℤ) ^ k, 1) =
          algebraMap (ℤ × ℤ) (FractionRing (ℤ × ℤ)) (1, 0) } := by rfl

private lemma mem_intProdDyadic_iff_exists {y : FractionRing (ℤ × ℤ)} :
    y ∈ intProdDyadic ↔ ∃ (m : ℤ) (k : ℕ),
      y = IsLocalization.mk' (FractionRing (ℤ × ℤ)) (m, (0 : ℤ))
        ⟨((2 : ℤ) ^ k, 1), twoPowPair_mem_nonZeroDivisors k⟩ := by
  constructor
  · intro hy
    rw [intProdDyadic_def] at hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro x ⟨k, hk⟩
      exact ⟨1, k, (IsLocalization.eq_mk'_iff_mul_eq).mpr hk⟩
    · refine ⟨0, 0, ?_⟩
      exact (IsLocalization.mk'_zero ⟨((2 : ℤ) ^ 0, 1), twoPowPair_mem_nonZeroDivisors 0⟩).symm
    · rintro _ _ _ _ ⟨m₁, k₁, rfl⟩ ⟨m₂, k₂, rfl⟩
      refine ⟨(2 : ℤ) ^ k₂ * m₁ + (2 : ℤ) ^ k₁ * m₂, k₁ + k₂, ?_⟩
      rw [← IsLocalization.mk'_add]
      congr 1
      · ext <;> simp [mul_comm]
      · ext <;> simp [pow_add]
    · rintro ⟨r₁, r₂⟩ _ _ ⟨m, k, rfl⟩
      refine ⟨r₁ * m, k, ?_⟩
      rw [Algebra.smul_def, IsLocalization.mul_mk'_eq_mk'_of_mul]
      congr 1; ext <;> simp
  · rintro ⟨m, k, rfl⟩
    have hgen : IsLocalization.mk' (FractionRing (ℤ × ℤ)) ((1, 0) : ℤ × ℤ)
        ⟨((2 : ℤ) ^ k, 1), twoPowPair_mem_nonZeroDivisors k⟩ ∈ intProdDyadic := by
      rw [intProdDyadic_def]
      exact Submodule.subset_span ⟨k, IsLocalization.mk'_spec _ _ _⟩
    have hsmul : ((m, (0 : ℤ)) : ℤ × ℤ) •
        IsLocalization.mk' (FractionRing (ℤ × ℤ)) ((1, 0) : ℤ × ℤ)
          ⟨((2 : ℤ) ^ k, 1), twoPowPair_mem_nonZeroDivisors k⟩ =
        IsLocalization.mk' (FractionRing (ℤ × ℤ)) (m, (0 : ℤ))
          ⟨((2 : ℤ) ^ k, 1), twoPowPair_mem_nonZeroDivisors k⟩ := by
      rw [Algebra.smul_def, IsLocalization.mul_mk'_eq_mk'_of_mul]
      congr 1; ext <;> simp
    exact hsmul ▸ Submodule.smul_mem _ _ hgen

private lemma mul_algebraMap_one_zero_eq_zero_of_mem_ringColon_intProdDyadic
    {x : FractionRing (ℤ × ℤ)} (hx : x ∈ ringColon intProdDyadic) :
    x * algebraMap (ℤ × ℤ) (FractionRing (ℤ × ℤ)) (1, 0) = 0 := by
  obtain ⟨⟨⟨a, b⟩, ⟨⟨s₁, s₂⟩, hs⟩⟩, hx_eq⟩ := IsLocalization.mk'_surjective (ℤ × ℤ)⁰ x
  dsimp only at hx_eq
  subst hx_eq
  have ha : a = 0 := by
    by_contra ha0
    let n : ℕ := a.natAbs + 1
    have hgen : IsLocalization.mk' (FractionRing (ℤ × ℤ)) ((1, 0) : ℤ × ℤ)
        ⟨((2 : ℤ) ^ n, 1), twoPowPair_mem_nonZeroDivisors n⟩ ∈ intProdDyadic :=
      mem_intProdDyadic_iff_exists.mpr ⟨1, n, rfl⟩
    obtain ⟨⟨u, v⟩, huv⟩ := Submodule.mem_one.mp (mem_ringColon_iff.mp hx _ hgen)
    rw [← IsLocalization.mk'_mul, IsLocalization.eq_mk'_iff_mul_eq] at huv
    have heq := IsFractionRing.injective (ℤ × ℤ) (FractionRing (ℤ × ℤ)) (by
      simpa only [← map_mul] using huv.symm)
    have hfst := congrArg Prod.fst heq
    simp only [Submonoid.coe_mul, Prod.fst_mul, mul_one] at hfst
    have hdvd : ((2 : ℤ) ^ n) ∣ a := ⟨u * s₁, by rw [hfst]; ring⟩
    have hle : (2 ^ n : ℕ) ≤ a.natAbs := by
      have hpos : (0 : ℤ) < a.natAbs := Int.natCast_pos.mpr (Int.natAbs_pos.mpr ha0)
      have hle' := Int.le_of_dvd hpos (Int.dvd_natAbs.mpr hdvd)
      exact_mod_cast hle'
    have hlt : a.natAbs < 2 ^ n := lt_of_lt_of_le (Nat.lt_succ_self _) Nat.lt_two_pow_self.le
    omega
  rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul]
  have hzero : ((1, 0) : ℤ × ℤ) * (a, b) = (0, 0) := by ext <;> simp [ha]
  rw [hzero]
  exact IsLocalization.mk'_zero ⟨(s₁, s₂), hs⟩

private lemma threeInv_mem_vRingStarOperation_intProdDyadic :
    IsLocalization.mk' (FractionRing (ℤ × ℤ)) ((1, 0) : ℤ × ℤ)
        ⟨(3, 1), threeOnePair_mem_nonZeroDivisors⟩ ∈
      vRingStarOperation (ℤ × ℤ) (FractionRing (ℤ × ℤ)) intProdDyadic := by
  rw [vRingStarOperation_apply, mem_ringColon_iff]
  intro x hx
  have hx0 := mul_algebraMap_one_zero_eq_zero_of_mem_ringColon_intProdDyadic hx
  have hmul : IsLocalization.mk' (FractionRing (ℤ × ℤ)) ((1, 0) : ℤ × ℤ)
        ⟨(3, 1), threeOnePair_mem_nonZeroDivisors⟩ * x = 0 := by
    have hu : IsUnit (algebraMap (ℤ × ℤ) (FractionRing (ℤ × ℤ)) (3, 1)) :=
      IsLocalization.map_units _ ⟨(3, 1), threeOnePair_mem_nonZeroDivisors⟩
    apply hu.mul_left_cancel
    rw [mul_zero, ← mul_assoc, IsLocalization.mk'_spec'_mk, mul_comm, hx0]
  rw [hmul]
  exact Submodule.zero_mem _

private lemma not_mem_tRingStarOperation_intProdDyadic :
    IsLocalization.mk' (FractionRing (ℤ × ℤ)) ((1, 0) : ℤ × ℤ)
        ⟨(3, 1), threeOnePair_mem_nonZeroDivisors⟩ ∉
      tRingStarOperation (ℤ × ℤ) (FractionRing (ℤ × ℤ)) intProdDyadic := by
  classical
  intro hz
  rw [tRingStarOperation_def] at hz
  obtain ⟨F, hFE, ⟨T, hT⟩, hzF⟩ := RingStarOperation.mem_finitary_iff.mp hz
  have hmem : ∀ t : T, ∃ m : ℤ, ∃ k : ℕ, (t : FractionRing (ℤ × ℤ)) =
      IsLocalization.mk' (FractionRing (ℤ × ℤ)) (m, (0 : ℤ))
        ⟨((2 : ℤ) ^ k, 1), twoPowPair_mem_nonZeroDivisors k⟩ := fun t ↦
    mem_intProdDyadic_iff_exists.mp (hFE (by rw [← hT]; exact Submodule.subset_span t.property))
  choose m k hk using hmem
  let M : ℕ := T.attach.sup fun t ↦ k t
  have hcolon : algebraMap (ℤ × ℤ) (FractionRing (ℤ × ℤ)) ((2 : ℤ) ^ M, 0) ∈ ringColon F := by
    rw [mem_ringColon_iff]
    intro y hy
    rw [← hT] at hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro t ht
      have htk : t = IsLocalization.mk' (FractionRing (ℤ × ℤ)) (m ⟨t, ht⟩, (0 : ℤ))
          ⟨((2 : ℤ) ^ k ⟨t, ht⟩, 1), twoPowPair_mem_nonZeroDivisors (k ⟨t, ht⟩)⟩ := hk ⟨t, ht⟩
      rw [htk]
      have hle : k ⟨t, ht⟩ ≤ M := Finset.le_sup (Finset.mem_attach T ⟨t, ht⟩)
      refine Submodule.mem_one.mpr ⟨((2 : ℤ) ^ (M - k ⟨t, ht⟩) * m ⟨t, ht⟩, 0), ?_⟩
      rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.eq_mk'_iff_mul_eq, ← map_mul]
      congr 1
      ext
      · simp only [Prod.fst_mul]
        rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hle]
      · simp
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
    · intro r a _ ha
      rw [Algebra.smul_def, mul_left_comm, ← Algebra.smul_def]
      exact (1 : Submodule (ℤ × ℤ) (FractionRing (ℤ × ℤ))).smul_mem r ha
  rw [vRingStarOperation_apply, mem_ringColon_iff] at hzF
  obtain ⟨⟨u, v⟩, huv⟩ := Submodule.mem_one.mp (hzF _ hcolon)
  rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.eq_mk'_iff_mul_eq,
    ← map_mul] at huv
  have heq := IsFractionRing.injective (ℤ × ℤ) (FractionRing (ℤ × ℤ)) huv
  have hfst := congrArg Prod.fst heq
  simp only [Prod.fst_mul, mul_one] at hfst
  have hdvd3 : (3 : ℤ) ∣ (2 : ℤ) ^ M := ⟨u, by rw [← hfst, mul_comm]⟩
  have hnot3 : ¬ (3 : ℕ) ∣ 2 ^ M := fun h ↦ by
    have hcop : Nat.Coprime 3 (2 ^ M) := (by decide : Nat.Coprime 3 2).pow_right M
    have hd1 : 3 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h
    exact absurd (Nat.dvd_one.mp hd1) (by decide)
  exact hnot3 (Int.natCast_dvd_natCast.mp (by simpa using hdvd3))

/-- Strict separation on `ℤ × ℤ`:
`⊥ < vRingStarOperation (ℤ × ℤ) (FractionRing (ℤ × ℤ))`. -/
theorem bot_lt_vRingStarOperation_intProdInt :
    (⊥ : RingStarOperation (ℤ × ℤ) (FractionRing (ℤ × ℤ))) <
      vRingStarOperation (ℤ × ℤ) (FractionRing (ℤ × ℤ)) := by
  refine bot_le.lt_of_ne fun h ↦ ?_
  have heq := DFunLike.congr_fun h intProdDyadic
  rw [RingStarOperation.bot_apply] at heq
  have hz_mem := threeInv_mem_vRingStarOperation_intProdDyadic
  rw [← heq] at hz_mem
  exact not_mem_tRingStarOperation_intProdDyadic
    ((tRingStarOperation (ℤ × ℤ) (FractionRing (ℤ × ℤ))).le_self intProdDyadic hz_mem)

/-- Strict separation on `ℤ × ℤ`:
`tRingStarOperation (ℤ × ℤ) (FractionRing (ℤ × ℤ)) <`
`vRingStarOperation (ℤ × ℤ) (FractionRing (ℤ × ℤ))`. -/
theorem tRingStarOperation_lt_vRingStarOperation_intProdInt :
    tRingStarOperation (ℤ × ℤ) (FractionRing (ℤ × ℤ)) <
      vRingStarOperation (ℤ × ℤ) (FractionRing (ℤ × ℤ)) := by
  refine (RingStarOperation.finitary_le _).lt_of_ne fun h ↦ ?_
  have heq := DFunLike.congr_fun h intProdDyadic
  have hz_mem := threeInv_mem_vRingStarOperation_intProdDyadic
  rw [← heq] at hz_mem
  exact not_mem_tRingStarOperation_intProdDyadic hz_mem

/-- Concrete nontriviality witness for `RingStarOperation` over `ℤ × ℤ`. -/
instance instNontrivialRingStarOperationIntProdInt :
    Nontrivial (RingStarOperation (ℤ × ℤ) (FractionRing (ℤ × ℤ))) :=
  ⟨⟨⊥, vRingStarOperation (ℤ × ℤ) (FractionRing (ℤ × ℤ)),
    bot_lt_vRingStarOperation_intProdInt.ne⟩⟩

end IntProdIntWitness

end PaperLib.RingTheory
