module

public import Mathlib.RingTheory.FractionalIdeal.Inverse
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

/-!
# Semistar Operations, Finitary Companions, Quasi-Closed Ideals, and Minimal Primes

Let $R$ be an integral domain with fraction field $K$. This module develops Okabe–Matsuda
semistar operations on `Submodule R K`, their bounded order lattice, basic calculus, overring
and divisorial operations, finitary companions, stability, quasi-$\star$-ideals, minimal-prime
preservation theorems, $\star$-SFT definitions, and concrete $(\mathbb{Z}, \mathbb{Q})$ witnesses.

## Main definitions

- `PaperLib.RingTheory.SemistarOperation`, `PaperLib.RingTheory.SemistarOperation.ofNonzero`:
  bundled Okabe–Matsuda semistar operations on `Submodule R K` fixing `⊥` and commuting with
  pointwise scaling.
- `PaperLib.RingTheory.dSemistarOperation`, `PaperLib.RingTheory.eSemistarOperation`,
  `PaperLib.RingTheory.SemistarOperation.instBoundedOrder`: bottom ($d$) and top ($e$) endpoints
  of the pointwise partial order.
- `PaperLib.RingTheory.SemistarOperation.oneSubalgebra`,
  `PaperLib.RingTheory.SemistarOperation.IsSemistar`,
  `PaperLib.RingTheory.semistarColon`, `PaperLib.RingTheory.vSemistarFun`,
  `PaperLib.RingTheory.vSemistarOperation`,
  `PaperLib.RingTheory.SemistarOperation.ofSubalgebra`,
  `PaperLib.RingTheory.SemistarOperation.finitary`,
  `PaperLib.RingTheory.SemistarOperation.IsFinitary`,
  `PaperLib.RingTheory.tSemistarOperation`,
  `PaperLib.RingTheory.SemistarOperation.IsStable`,
  `PaperLib.RingTheory.SemistarOperation.IsSemistarFinite`: overrings, `(semi)star` operations,
  divisorial $v$- and finitary $t$-operations, stability, and $\star$-finiteness.
- `PaperLib.RingTheory.SemistarOperation.idealClosure`,
  `PaperLib.RingTheory.SemistarOperation.IsQuasiIdeal`,
  `PaperLib.RingTheory.SemistarOperation.IsQuasiPrime`,
  `PaperLib.RingTheory.SemistarOperation.semistarMinimalPrimes`,
  `PaperLib.RingTheory.SemistarOperation.IsSemistarSFTIdeal`,
  `PaperLib.RingTheory.SemistarOperation.IsSemistarSFTRing`: quasi-$\star$-ideals, minimal
  quasi-$\star$-primes, and $\star$-SFT ideals and rings.

## Main results

- `PaperLib.RingTheory.vSemistarFun_eq_double_colon`,
  `PaperLib.RingTheory.SemistarOperation.isSemistar_iff_le_vSemistarOperation`: double-colon
  formula for $v_R$ on nonzero submodules and maximality of $v_R$ among `(semi)star` operations.
- `PaperLib.RingTheory.SemistarOperation.iSup_apply_of_directed`,
  `PaperLib.RingTheory.SemistarOperation.isSemistarFinite_map_iff_exists_ideal_fg_le`:
  directed-union commutation and finitely generated subideal descent for finitary operations.
- `PaperLib.RingTheory.SemistarOperation.IsQuasiIdeal.of_mem_minimalPrimes`: El Baghdadi–Fontana
  minimal-prime quasi-closedness for finitary semistar operations.
- `PaperLib.RingTheory.SemistarOperation.IsQuasiIdeal.of_le_isPrime_of_isStable`: Fontana–Huckaba
  downward prime stability.
- `SemistarOperation.semistarMinimalPrimes_eq_minimalPrimes_idealClosure_of_isFinitary`:
  identification $\star_f\text{-}\mathrm{Min}(I) = \mathrm{Min}(I^{\star_f} \cap R)$
  (in `PaperLib.RingTheory`).
- `PaperLib.RingTheory.SemistarOperation.dyadicSubalgebra`,
  `PaperLib.RingTheory.SemistarOperation.bot_lt_ofSubalgebra_dyadic`,
  `PaperLib.RingTheory.SemistarOperation.not_isFinitary_vSemistarOperation_int`,
  `PaperLib.RingTheory.SemistarOperation.tSemistarOperation_lt_vSemistarOperation_int`:
  concrete $(\mathbb{Z}, \mathbb{Q})$ separation witnesses.

## References

- A. Okabe and R. Matsuda, *Semistar-operations on integral domains*, Math. J. Toyama Univ.
  **17** (1994), 1–21.
- M. Fontana and J. A. Huckaba, *Localizing systems and semistar operations*, in *Non-Noetherian
  Commutative Ring Theory*, Kluwer, 2000, pp. 169–197.
- M. Fontana and K. A. Loper, *Nagata rings, Kronecker function rings, and related semistar
  operations*, Comm. Algebra **31** (2003), 4775–4805.
- S. El Baghdadi and M. Fontana, *Semistar linkedness and flatness, Prüfer semistar
  multiplication domains*, Comm. Algebra **32** (2004), 1101–1126.
- R. Gilmer, *Multiplicative Ideal Theory*, Marcel Dekker, 1972.
* Parviz Sahandi, *Minimal Prime Ideals and Semistar Operations*, arXiv:0809.1307 (2008) (source
  licensed under CC-PDDC).
-/

public section

open scoped nonZeroDivisors Pointwise

namespace PaperLib.RingTheory

section BasicHelpers

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

private lemma smul_ne_bot {x : K} (hx : x ≠ 0) {E : Submodule R K} (hE : E ≠ ⊥) : x • E ≠ ⊥ := by
  obtain ⟨y, hyE, hy0⟩ := E.exists_mem_ne_zero_of_ne_bot hE
  exact (Submodule.ne_bot_iff _).mpr
    ⟨x • y, Submodule.smul_mem_pointwise_smul y x E hyE, mul_ne_zero hx hy0⟩

private lemma span_K_eq_top_of_ne_bot {E : Submodule R K} (hE : E ≠ ⊥) :
    Submodule.span K (E : Set K) = ⊤ := by
  obtain ⟨y, hyE, hy0⟩ := E.exists_mem_ne_zero_of_ne_bot hE
  exact Submodule.eq_top_iff'.mpr fun z ↦ by
    simpa only [smul_eq_mul, inv_mul_cancel_right₀ hy0] using
      (Submodule.span K (E : Set K)).smul_mem (z * y⁻¹) (Submodule.subset_span hyE)

private lemma restrictScalars_smul_subalgebra (S : Subalgebra R K) (c : K) (N : Submodule S K) :
    (c • N).restrictScalars R = c • (N.restrictScalars R) := by
  ext x; simp [Submodule.mem_smul_pointwise_iff_exists]

variable [IsDomain R] [IsFractionRing R K]

private lemma inf_eq_bot_iff_of_isFractionRing (E F : Submodule R K) :
    E ⊓ F = ⊥ ↔ E = ⊥ ∨ F = ⊥ := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl); exacts [bot_inf_eq _, inf_bot_eq _]⟩
  by_contra! hne
  obtain ⟨e, heE, he0⟩ := E.exists_mem_ne_zero_of_ne_bot hne.1
  obtain ⟨f, hfF, hf0⟩ := F.exists_mem_ne_zero_of_ne_bot hne.2
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj R⁰ e
  obtain ⟨⟨c, d⟩, hcd⟩ := IsLocalization.surj R⁰ f
  have hc0 : c ≠ 0 := fun hc ↦ hf0 <| (mul_eq_zero.mp (hcd.trans (by rw [hc, _root_.map_zero])))
    |>.resolve_right (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.property)
  have heq : (c * (b : R)) • e = (a * (d : R)) • f := by
    simp only [Algebra.smul_def, _root_.map_mul]
    calc algebraMap R K c * algebraMap R K (b : R) * e
        = algebraMap R K c * (e * algebraMap R K (b : R)) := by ring
      _ = algebraMap R K a * (f * algebraMap R K (d : R)) := by rw [hab, ← hcd, mul_comm]
      _ = algebraMap R K a * algebraMap R K (d : R) * f := by ring
  have hmem : (c * (b : R)) • e ∈ (⊥ : Submodule R K) :=
    h ▸ ⟨E.smul_mem _ heE, heq ▸ F.smul_mem _ hfF⟩
  rw [Submodule.mem_bot, Algebra.smul_def, mul_eq_zero] at hmem
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mul_mem (mem_nonZeroDivisors_iff_ne_zero.mpr hc0) b.property) (hmem.resolve_right he0)

end BasicHelpers

/-- A bundled Okabe–Matsuda *semistar operation* on `Submodule R K` is a closure operator fixing
`⊥` and commuting with pointwise scaling `x • E` for all `x : K`. -/
structure SemistarOperation (R K : Type*) [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] extends ClosureOperator (Submodule R K) where
  /-- The zero submodule `⊥` is closed. -/
  map_bot' : toClosureOperator ⊥ = ⊥
  /-- Semistar closure commutes with pointwise scaling by field elements `x : K`. -/
  map_smul' : ∀ (x : K) (E : Submodule R K), toClosureOperator (x • E) = x • toClosureOperator E

namespace SemistarOperation

section Core

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- Function coercion from a semistar operation to a self-map on `Submodule R K`. -/
@[macro_inline] instance instFunLike :
    FunLike (SemistarOperation R K) (Submodule R K) (Submodule R K) where
  coe s := s.toClosureOperator
  coe_injective := by rintro ⟨c₁, _, _⟩ ⟨c₂, _, _⟩ h; congr; exact DFunLike.coe_injective h

/-- Order-preserving map class instance for `PaperLib.RingTheory.SemistarOperation`. -/
instance instOrderHomClass :
    OrderHomClass (SemistarOperation R K) (Submodule R K) (Submodule R K) where
  map_rel s _ _ h := s.toClosureOperator.monotone h

@[simp, grind =] theorem coe_toClosureOperator (s : SemistarOperation R K) :
    (s.toClosureOperator : Submodule R K → Submodule R K) = s := by rfl

@[ext] theorem ext {s₁ s₂ : SemistarOperation R K} (h : ∀ E, s₁ E = s₂ E) : s₁ = s₂ :=
  DFunLike.ext s₁ s₂ h

theorem le_self (s : SemistarOperation R K) (E : Submodule R K) : E ≤ s E :=
  s.toClosureOperator.le_closure E

theorem mono (s : SemistarOperation R K) : Monotone s := s.toClosureOperator.monotone

@[simp, grind =] theorem idempotent (s : SemistarOperation R K) (E : Submodule R K) :
    s (s E) = s E := s.toClosureOperator.idempotent E

@[simp, grind =] theorem map_bot (s : SemistarOperation R K) : s ⊥ = ⊥ := s.map_bot'

@[simp, grind =] theorem map_smul (s : SemistarOperation R K) (x : K) (E : Submodule R K) :
    s (x • E) = x • s E := s.map_smul' x E

@[simp, grind =] theorem map_eq_bot_iff (s : SemistarOperation R K) {E : Submodule R K} :
    s E = ⊥ ↔ E = ⊥ :=
  ⟨fun h ↦ le_bot_iff.mp (h ▸ s.le_self E), fun h ↦ by rw [h, s.map_bot]⟩

/-- Multiplication by a principal submodule `span R {x}` commutes with `s`. -/
theorem map_spanSingleton_mul (s : SemistarOperation R K) (x : K) (E : Submodule R K) :
    s (Submodule.span R {x} * E) = Submodule.span R {x} * s E := by
  rw [Submodule.span_singleton_mul, Submodule.span_singleton_mul, s.map_smul]

/-- Evaluating `s` on `Submodule.span R {x}` gives `x • s 1`. -/
theorem map_spanSingleton (s : SemistarOperation R K) (x : K) :
    s (Submodule.span R {x}) = x • s 1 := by rw [← Submodule.smul_one_eq_span, s.map_smul]

/-- Pointwise partial order on semistar operations: `s₁ ≤ s₂` iff `∀ E, s₁ E ≤ s₂ E`. -/
instance instPartialOrder : PartialOrder (SemistarOperation R K) :=
  PartialOrder.lift (⇑·) DFunLike.coe_injective

theorem le_def {s₁ s₂ : SemistarOperation R K} : s₁ ≤ s₂ ↔ ∀ E, s₁ E ≤ s₂ E := Iff.rfl

private noncomputable def extendNonzero
    (f : {E : Submodule R K // E ≠ ⊥} → {E : Submodule R K // E ≠ ⊥})
    (E : Submodule R K) : Submodule R K := ⨆ (h : E ≠ ⊥), (f ⟨E, h⟩ : Submodule R K)

omit [IsDomain R] [IsFractionRing R K] in
private lemma extendNonzero_bot (f : {E : Submodule R K // E ≠ ⊥} → {E : Submodule R K // E ≠ ⊥}) :
    extendNonzero f ⊥ = ⊥ := by simp [extendNonzero]

omit [IsDomain R] [IsFractionRing R K] in
private lemma extendNonzero_of_ne_bot
    (f : {E : Submodule R K // E ≠ ⊥} → {E : Submodule R K // E ≠ ⊥})
    {E : Submodule R K} (hE : E ≠ ⊥) :
    extendNonzero f E = (f ⟨E, hE⟩ : Submodule R K) := by rw [extendNonzero]; exact iSup_pos hE

/-- Constructs a `SemistarOperation R K` from a map on nonzero $R$-submodules of $K$ satisfying
$\star_1$, $\star_2$, $\star_3$ by sending $\bot \mapsto \bot$. -/
noncomputable def ofNonzero (f : {E : Submodule R K // E ≠ ⊥} → {E : Submodule R K // E ≠ ⊥})
    (hsmul : ∀ (x : K) (_ : x ≠ 0) (E : Submodule R K) (hE : E ≠ ⊥) (hxE : x • E ≠ ⊥),
      (f ⟨x • E, hxE⟩ : Submodule R K) = x • (f ⟨E, hE⟩ : Submodule R K))
    (hmono : Monotone f) (hle : ∀ E, E ≤ f E) (hidem : ∀ E, f (f E) = f E) :
    SemistarOperation R K where
  toClosureOperator := ClosureOperator.mk' (extendNonzero f)
    (fun E₁ E₂ hE ↦ by
      by_cases h1 : E₁ = ⊥
      · rw [h1, extendNonzero_bot]; exact bot_le
      · have h2 : E₂ ≠ ⊥ := fun h20 ↦ h1 (le_bot_iff.mp (h20 ▸ hE))
        rw [extendNonzero_of_ne_bot f h1, extendNonzero_of_ne_bot f h2]; exact hmono hE)
    (fun E ↦ by
      by_cases hE : E = ⊥
      · rw [hE, extendNonzero_bot]
      · rw [extendNonzero_of_ne_bot f hE]; exact hle ⟨E, hE⟩)
    (fun E ↦ by
      by_cases hE : E = ⊥
      · rw [hE, extendNonzero_bot, extendNonzero_bot]
      · rw [extendNonzero_of_ne_bot f hE, extendNonzero_of_ne_bot f (f ⟨E, hE⟩).property]
        exact le_of_eq (congrArg Subtype.val (hidem ⟨E, hE⟩)))
  map_bot' := extendNonzero_bot f
  map_smul' x E := by
    change extendNonzero f (x • E) = x • extendNonzero f E
    by_cases hx : x = 0
    · rw [hx, zero_smul, Submodule.zero_eq_bot, extendNonzero_bot, zero_smul, Submodule.zero_eq_bot]
    · by_cases hE : E = ⊥
      · rw [hE, Submodule.smul_bot', extendNonzero_bot, Submodule.smul_bot']
      · have hxE : x • E ≠ ⊥ := smul_ne_bot hx hE
        rw [extendNonzero_of_ne_bot f hxE, extendNonzero_of_ne_bot f hE]; exact hsmul x hx E hE hxE

/-- Evaluating `SemistarOperation.ofNonzero` at `⊥` gives `⊥`. -/
@[grind =] theorem ofNonzero_bot
    {f : {E : Submodule R K // E ≠ ⊥} → {E : Submodule R K // E ≠ ⊥}}
    {hsmul : ∀ (x : K) (_ : x ≠ 0) (E : Submodule R K) (hE : E ≠ ⊥) (hxE : x • E ≠ ⊥),
      (f ⟨x • E, hxE⟩ : Submodule R K) = x • (f ⟨E, hE⟩ : Submodule R K)}
    {hmono : Monotone f} {hle : ∀ E, E ≤ f E} {hidem : ∀ E, f (f E) = f E} :
    ofNonzero f hsmul hmono hle hidem ⊥ = ⊥ := extendNonzero_bot f

@[simp, grind =] theorem ofNonzero_apply_of_ne_bot
    {f : {E : Submodule R K // E ≠ ⊥} → {E : Submodule R K // E ≠ ⊥}}
    {hsmul : ∀ (x : K) (_ : x ≠ 0) (E : Submodule R K) (hE : E ≠ ⊥) (hxE : x • E ≠ ⊥),
      (f ⟨x • E, hxE⟩ : Submodule R K) = x • (f ⟨E, hE⟩ : Submodule R K)}
    {hmono : Monotone f} {hle : ∀ E, E ≤ f E} {hidem : ∀ E, f (f E) = f E}
    {E : Submodule R K} (hE : E ≠ ⊥) :
    ofNonzero f hsmul hmono hle hidem E = (f ⟨E, hE⟩ : Submodule R K) :=
  extendNonzero_of_ne_bot f hE

end Core

end SemistarOperation

section LatticeEndpoints

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

variable (R K) in
/-- The trivial ($d$-) semistar operation sending every $R$-submodule $E$ of $K$ to itself. -/
@[expose] def dSemistarOperation : SemistarOperation R K where
  toClosureOperator := ClosureOperator.id (Submodule R K)
  map_bot' := rfl
  map_smul' _ _ := rfl

theorem dSemistarOperation_def :
    (dSemistarOperation R K : Submodule R K → Submodule R K) = id := by rfl

@[simp, grind =] theorem dSemistarOperation_apply (E : Submodule R K) :
    dSemistarOperation R K E = E := by rfl

private noncomputable def eSemistarFun (E : Submodule R K) : Submodule R K :=
  (Submodule.span K (E : Set K)).restrictScalars R

omit [IsDomain R] [IsFractionRing R K] in
private lemma eSemistarFun_bot : eSemistarFun (R := R) (K := K) ⊥ = ⊥ := by simp [eSemistarFun]

omit [IsDomain R] [IsFractionRing R K] in
private lemma eSemistarFun_of_ne_bot {E : Submodule R K} (hE : E ≠ ⊥) :
    eSemistarFun (R := R) (K := K) E = ⊤ := by
  rw [eSemistarFun, span_K_eq_top_of_ne_bot hE, Submodule.restrictScalars_top]

variable (R K) in
/-- The largest ($e$-) semistar operation sending `E` to the `R`-restriction of its $K$-span. -/
noncomputable def eSemistarOperation : SemistarOperation R K where
  toClosureOperator := ClosureOperator.mk' (eSemistarFun (R := R) (K := K))
    (fun _ _ h ↦ Submodule.span_mono h) (fun _ _ hx ↦ Submodule.subset_span hx)
    (fun E ↦ by
      by_cases hE : E = ⊥
      · rw [hE, eSemistarFun_bot, eSemistarFun_bot]
      · rw [eSemistarFun_of_ne_bot hE, eSemistarFun_of_ne_bot top_ne_bot])
  map_bot' := eSemistarFun_bot
  map_smul' x E := by
    change eSemistarFun (x • E) = x • eSemistarFun E
    by_cases hx : x = 0
    · rw [hx, zero_smul, Submodule.zero_eq_bot, eSemistarFun_bot, zero_smul, Submodule.zero_eq_bot]
    · by_cases hE : E = ⊥
      · rw [hE, Submodule.smul_bot', eSemistarFun_bot, Submodule.smul_bot']
      · rw [eSemistarFun_of_ne_bot (smul_ne_bot hx hE), eSemistarFun_of_ne_bot hE]
        exact (Submodule.eq_top_iff'.mpr fun y ↦ (Submodule.mem_smul_pointwise_iff_exists y x ⊤).mpr
          ⟨x⁻¹ * y, Submodule.mem_top, by simp [smul_eq_mul, mul_inv_cancel_left₀ hx]⟩).symm

theorem eSemistarOperation_def (E : Submodule R K) :
    eSemistarOperation R K E = (Submodule.span K (E : Set K)).restrictScalars R := by rfl

@[simp, grind =] theorem eSemistarOperation_apply (E : Submodule R K) :
    eSemistarOperation R K E = (Submodule.span K (E : Set K)).restrictScalars R := by rfl

/-- On any nonzero submodule `E`, `PaperLib.RingTheory.eSemistarOperation R K E = ⊤`. -/
theorem eSemistarOperation_apply_of_ne_bot {E : Submodule R K} (hE : E ≠ ⊥) :
    eSemistarOperation R K E = ⊤ := eSemistarFun_of_ne_bot hE

end LatticeEndpoints

namespace SemistarOperation

section OrderAndCalculus

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- Bounded order on `SemistarOperation R K` between `dSemistarOperation` ($\bot$) and
`eSemistarOperation` ($\top$). -/
noncomputable instance instBoundedOrder : BoundedOrder (SemistarOperation R K) where
  bot := dSemistarOperation R K
  bot_le s E := s.le_self E
  top := eSemistarOperation R K
  le_top s E := by
    change s E ≤ eSemistarOperation R K E
    by_cases hE : E = ⊥
    · rw [hE, s.map_bot]; exact bot_le
    · rw [eSemistarOperation_apply_of_ne_bot hE]; exact le_top

theorem bot_eq_dSemistarOperation : (⊥ : SemistarOperation R K) = dSemistarOperation R K := by rfl

@[simp, grind =] theorem bot_apply (E : Submodule R K) : (⊥ : SemistarOperation R K) E = E := by
  rfl

theorem top_eq_eSemistarOperation : (⊤ : SemistarOperation R K) = eSemistarOperation R K := by rfl

@[simp, grind =] theorem top_apply (E : Submodule R K) :
    (⊤ : SemistarOperation R K) E = (Submodule.span K (E : Set K)).restrictScalars R := by rfl

theorem top_apply_of_ne_bot {E : Submodule R K} (hE : E ≠ ⊥) :
    (⊤ : SemistarOperation R K) E = ⊤ := eSemistarOperation_apply_of_ne_bot hE

/-- Default semistar operation on `Submodule R K`, given by $\bot = d$. -/
noncomputable instance instInhabited : Inhabited (SemistarOperation R K) where default := ⊥

variable (s : SemistarOperation R K)

/-- Left semistar-absorption for submodule multiplication: `s (s E * F) = s (E * F)`. -/
theorem map_mul_left (E F : Submodule R K) : s (s E * F) = s (E * F) := by
  refine le_antisymm ?_ (s.mono (by gcongr; exact s.le_self E))
  rw [← s.idempotent (E * F)]
  refine s.mono (Submodule.mul_le.mpr fun a ha b hb ↦ ?_)
  have hb_le : b • s E ≤ s (E * F) := by
    rw [← s.map_smul b E, ← Submodule.span_singleton_mul]
    have hmul : Submodule.span R {b} * E ≤ F * E := by
      gcongr; exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hb)
    exact s.mono (hmul.trans_eq (Submodule.mul_comm_of_commute fun _ _ _ _ ↦ mul_comm _ _))
  rw [mul_comm a b]; exact hb_le (Submodule.smul_mem_pointwise_smul a b (s E) ha)

/-- Right semistar-absorption for submodule multiplication: `s (E * s F) = s (E * F)`. -/
theorem map_mul_right (E F : Submodule R K) : s (E * s F) = s (E * F) := by
  have hcomm (A B : Submodule R K) : A * B = B * A :=
    Submodule.mul_comm_of_commute fun _ _ _ _ ↦ mul_comm _ _
  rw [hcomm E (s F), s.map_mul_left, hcomm F E]

/-- Two-sided semistar-absorption for submodule multiplication: `s (s E * s F) = s (E * F)`. -/
theorem map_mul (E F : Submodule R K) : s (s E * s F) = s (E * F) := by
  rw [s.map_mul_left, s.map_mul_right]

/-- Semistar-absorption for submodule powers: `s ((s E) ^ n) = s (E ^ n)`. -/
theorem map_pow (E : Submodule R K) (n : ℕ) : s (s E ^ n) = s (E ^ n) := by
  induction n with
  | zero => simp [pow_zero]
  | succ n ih => rw [Submodule.pow_succ, Submodule.pow_succ, s.map_mul_right, ← s.map_mul_left,
      ih, s.map_mul_left]

/-- Left semistar-absorption for submodule suprema: `s (s E ⊔ F) = s (E ⊔ F)`. -/
theorem map_sup_left (E F : Submodule R K) : s (s E ⊔ F) = s (E ⊔ F) :=
  s.toClosureOperator.closure_sup_closure_left E F

/-- Right semistar-absorption for submodule suprema: `s (E ⊔ s F) = s (E ⊔ F)`. -/
theorem map_sup_right (E F : Submodule R K) : s (E ⊔ s F) = s (E ⊔ F) :=
  s.toClosureOperator.closure_sup_closure_right E F

/-- Two-sided semistar-absorption for submodule suprema: `s (s E ⊔ s F) = s (E ⊔ F)`. -/
theorem map_sup (E F : Submodule R K) : s (s E ⊔ s F) = s (E ⊔ F) :=
  s.toClosureOperator.closure_sup_closure E F

/-- Left semistar-absorption for submodule addition: `s (s E + F) = s (E + F)`. -/
theorem map_add_left (E F : Submodule R K) : s (s E + F) = s (E + F) := s.map_sup_left E F

/-- Right semistar-absorption for submodule addition: `s (E + s F) = s (E + F)`. -/
theorem map_add_right (E F : Submodule R K) : s (E + s F) = s (E + F) := s.map_sup_right E F

/-- Two-sided semistar-absorption for submodule addition: `s (s E + s F) = s (E + F)`. -/
theorem map_add (E F : Submodule R K) : s (s E + s F) = s (E + F) := s.map_sup E F

/-- Semistar closure of a binary intersection is contained in the intersection of closures. -/
theorem map_inf_le (E F : Submodule R K) : s (E ⊓ F) ≤ s E ⊓ s F :=
  s.toClosureOperator.closure_inf_le E F

/-- The intersection of two $s$-closed submodules is $s$-closed. -/
theorem isClosed_inf {E F : Submodule R K} (hE : s E = E) (hF : s F = F) :
    s (E ⊓ F) = E ⊓ F :=
  le_antisymm ((s.map_inf_le E F).trans_eq (by rw [hE, hF])) (s.le_self (E ⊓ F))

/-- The intersection of two `s`-closures is `s`-closed: `s (s E ⊓ s F) = s E ⊓ s F`. -/
theorem map_inf_map (s : SemistarOperation R K) (E F : Submodule R K) :
    s (s E ⊓ s F) = s E ⊓ s F :=
  s.isClosed_inf (s.idempotent E) (s.idempotent F)

/-- Every `s`-closed intersection of submodules is `s`-closed: `s (sInf S) = sInf S`. -/
theorem isClosed_sInf {S : Set (Submodule R K)} (hS : ∀ E ∈ S, s E = E) :
    s (sInf S) = sInf S :=
  le_antisymm (le_sInf fun E hE ↦ (s.mono (sInf_le hE)).trans_eq (hS E hE)) (s.le_self _)

/-- Every indexed family of `s`-closed submodules has `s`-closed infimum. -/
theorem isClosed_iInf {ι : Sort*} {E : ι → Submodule R K} (hE : ∀ i, s (E i) = E i) :
    s (⨅ i, E i) = ⨅ i, E i :=
  s.isClosed_sInf (Set.forall_mem_range.mpr hE)

/-- Infima of `s`-closures are `s`-closed: `s (⨅ i, s (E i)) = ⨅ i, s (E i)`. -/
theorem map_iInf_map {ι : Sort*} (E : ι → Submodule R K) : s (⨅ i, s (E i)) = ⨅ i, s (E i) :=
  s.isClosed_iInf fun i ↦ s.idempotent (E i)

end OrderAndCalculus

section OneSubalgebraAndStar

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- The associated overring $R^\star = s(1)$ of a semistar operation `s`, as a `Subalgebra R K`. -/
@[expose] def oneSubalgebra (s : SemistarOperation R K) : Subalgebra R K where
  carrier := s 1
  add_mem' := (s 1).add_mem
  zero_mem' := (s 1).zero_mem
  mul_mem' {a b} ha hb := ((s.le_self (s 1 * s 1)).trans_eq (by rw [s.map_mul, mul_one]))
    (Submodule.mul_mem_mul ha hb)
  algebraMap_mem' r := s.le_self 1 (Submodule.algebraMap_mem r)

theorem oneSubalgebra_toSubmodule (s : SemistarOperation R K) :
    Subalgebra.toSubmodule s.oneSubalgebra = s 1 := by rfl

@[simp, grind =] theorem mem_oneSubalgebra_iff {s : SemistarOperation R K} {x : K} :
    x ∈ s.oneSubalgebra ↔ x ∈ s 1 := Iff.rfl

/-- Multiplication by `s.oneSubalgebra` preserves `s E`: `s.oneSubalgebra.toSubmodule * s E = s E`.
-/
theorem oneSubalgebra_toSubmodule_mul_map (s : SemistarOperation R K) (E : Submodule R K) :
    Subalgebra.toSubmodule s.oneSubalgebra * s E = s E :=
  le_antisymm (by
    rw [oneSubalgebra_toSubmodule]
    exact (s.le_self (s 1 * s E)).trans_eq (by rw [s.map_mul, Submodule.one_mul]))
    (calc s E = 1 * s E := (Submodule.one_mul (s E)).symm
      _ ≤ Subalgebra.toSubmodule s.oneSubalgebra * s E := by
        gcongr; rw [oneSubalgebra_toSubmodule]; exact s.le_self 1)

/-- A semistar operation `s` is a *(semi)star operation* if it fixes $1 = R$, i.e., `s 1 = 1`. -/
def IsSemistar (s : SemistarOperation R K) : Prop := s 1 = 1

theorem isSemistar_def (s : SemistarOperation R K) : s.IsSemistar ↔ s 1 = 1 := Iff.rfl

@[simp, grind =] theorem isSemistar_iff {s : SemistarOperation R K} :
    s.IsSemistar ↔ s 1 = 1 := Iff.rfl

/-- `s.IsSemistar` holds iff its overring `s.oneSubalgebra` equals `⊥` ($R$). -/
theorem isSemistar_iff_oneSubalgebra_eq_bot {s : SemistarOperation R K} :
    s.IsSemistar ↔ s.oneSubalgebra = ⊥ := by
  have hinj : Subalgebra.toSubmodule s.oneSubalgebra = Subalgebra.toSubmodule (⊥ : Subalgebra R K) ↔
      s.oneSubalgebra = ⊥ :=
    ⟨fun h ↦ SetLike.ext fun x ↦ SetLike.ext_iff.mp h x, fun h ↦ h ▸ rfl⟩
  rw [isSemistar_iff, ← hinj, oneSubalgebra_toSubmodule, Algebra.toSubmodule_bot,
    Submodule.one_eq_span]

/-- The trivial semistar operation `⊥ = d` is a `(semi)star` operation. -/
theorem isSemistar_bot : (⊥ : SemistarOperation R K).IsSemistar := by simp


end OneSubalgebraAndStar

end SemistarOperation

section VSemistar

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

/-- The colon $R$-submodule $(R :_K E) = \{x \in K \mid x E \subseteq R\}$ of `E`. -/
@[expose] def semistarColon (E : Submodule R K) : Submodule R K where
  carrier := { x : K | ∀ y ∈ E, x * y ∈ (1 : Submodule R K) }
  add_mem' hx hy y hyE := by rw [add_mul]; exact (1 : Submodule R K).add_mem (hx y hyE) (hy y hyE)
  zero_mem' y _ := by rw [zero_mul]; exact (1 : Submodule R K).zero_mem
  smul_mem' r x hx y hyE := by
    rw [smul_mul_assoc]; exact (1 : Submodule R K).smul_mem r (hx y hyE)

theorem semistarColon_def (E : Submodule R K) :
    (semistarColon E : Set K) = { x : K | ∀ y ∈ E, x * y ∈ (1 : Submodule R K) } := by rfl

@[grind =] theorem mem_semistarColon_iff {E : Submodule R K} {x : K} :
    x ∈ semistarColon E ↔ ∀ y ∈ E, x * y ∈ (1 : Submodule R K) := Iff.rfl

/-- The divisorial closure map on `Submodule R K`, defined as the intersection of all principal
fractional overmodules $x R \ge E$. -/
@[expose] noncomputable def vSemistarFun (E : Submodule R K) : Submodule R K :=
  ⨅ (x : K) (_ : E ≤ x • (1 : Submodule R K)), x • (1 : Submodule R K)

theorem vSemistarFun_def (E : Submodule R K) :
    vSemistarFun E = ⨅ (x : K) (_ : E ≤ x • (1 : Submodule R K)), x • (1 : Submodule R K) := by
  rfl

/-- For every nonzero $R$-submodule `E` of `K`, `PaperLib.RingTheory.vSemistarFun E` equals
`semistarColon (semistarColon E)`. -/
theorem vSemistarFun_eq_double_colon {E : Submodule R K} (hE : E ≠ ⊥) :
    vSemistarFun E = semistarColon (semistarColon E) := by
  refine le_antisymm ?_ ?_
  · intro z hz x hx
    by_cases hx0 : x = 0
    · rw [mul_comm, hx0, zero_mul]; exact (1 : Submodule R K).zero_mem
    · have hEx : E ≤ x⁻¹ • (1 : Submodule R K) := fun y hy ↦ by
        rw [Submodule.mem_smul_iff_inv_mul_mem (inv_ne_zero hx0), inv_inv]; exact hx y hy
      have hz' := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hz x⁻¹) hEx
      rw [mul_comm]; exact (by simpa only [inv_inv] using
        (Submodule.mem_smul_iff_inv_mul_mem (inv_ne_zero hx0)).mp hz')
  · intro z hz; rw [vSemistarFun_def, Submodule.mem_iInf]; intro c
    rw [Submodule.mem_iInf]; intro hEc
    have hc0 : c ≠ 0 := by
      rintro rfl; rw [zero_smul, Submodule.zero_eq_bot, le_bot_iff] at hEc; exact hE hEc
    exact (Submodule.mem_smul_iff_inv_mul_mem hc0).mpr
      (by rw [mul_comm]; exact hz c⁻¹ (fun y hy ↦ (Submodule.mem_smul_iff_inv_mul_mem hc0).mp
        (hEc hy)))

variable [IsDomain R] [IsFractionRing R K]

omit [IsDomain R] [IsFractionRing R K] in
private lemma vSemistarFun_mono : Monotone (vSemistarFun (R := R) (K := K)) :=
  fun _ _ hEF ↦ iInf₂_mono' fun x hx ↦ ⟨x, hEF.trans hx, le_rfl⟩

omit [IsDomain R] [IsFractionRing R K] in
private lemma vSemistarFun_bot : vSemistarFun (R := R) (K := K) ⊥ = ⊥ :=
  le_bot_iff.mp ((iInf₂_le (0 : K) (by simp)).trans (by simp))

variable (R K) in
/-- The divisorial ($v$-) semistar operation on `Submodule R K`. -/
noncomputable def vSemistarOperation : SemistarOperation R K where
  toClosureOperator := ClosureOperator.mk' vSemistarFun vSemistarFun_mono
    (fun _ ↦ le_iInf₂ fun _ hx ↦ hx) (fun _ ↦ le_iInf₂ fun x hx ↦ iInf₂_le x (iInf₂_le x hx))
  map_bot' := vSemistarFun_bot
  map_smul' c E := by
    change vSemistarFun (c • E) = c • vSemistarFun E
    by_cases hc : c = 0
    · rw [hc, zero_smul, Submodule.zero_eq_bot, vSemistarFun_bot, zero_smul, Submodule.zero_eq_bot]
    · have hle (a : K) (ha : a ≠ 0) (A : Submodule R K) :
          a • vSemistarFun A ≤ vSemistarFun (a • A) := by
        refine le_iInf₂ fun y hy ↦ ?_
        have hAy : A ≤ (a⁻¹ * y) • (1 : Submodule R K) := fun z hz ↦ by
          simpa only [← mul_smul, inv_mul_cancel₀ ha, one_smul] using
            Submodule.smul_mem_pointwise_smul (a • z) a⁻¹ (y • 1)
              (hy (Submodule.smul_mem_pointwise_smul z a A hz))
        calc a • vSemistarFun A ≤ a • ((a⁻¹ * y) • (1 : Submodule R K)) :=
              smul_mono_right a (iInf₂_le (a⁻¹ * y) hAy)
          _ = y • (1 : Submodule R K) := by rw [← mul_smul, mul_inv_cancel_left₀ ha]
      refine le_antisymm ?_ (hle c hc E)
      have hinv := hle c⁻¹ (inv_ne_zero hc) (c • E)
      rw [← mul_smul, inv_mul_cancel₀ hc, one_smul] at hinv
      calc vSemistarFun (c • E) = c • (c⁻¹ • vSemistarFun (c • E)) := by
            rw [← mul_smul, mul_inv_cancel₀ hc, one_smul]
        _ ≤ c • vSemistarFun E := smul_mono_right c hinv

theorem vSemistarOperation_def :
    (vSemistarOperation R K : Submodule R K → Submodule R K) = vSemistarFun := by rfl

@[simp, grind =] theorem vSemistarOperation_apply (E : Submodule R K) :
    vSemistarOperation R K E = vSemistarFun E := by rfl

/-- The divisorial semistar operation fixes $1 = R$: `vSemistarOperation R K 1 = 1`. -/
@[grind =] theorem vSemistarOperation_one_eq_one : vSemistarOperation R K 1 = 1 :=
  le_antisymm ((iInf₂_le (1 : K) (by simp)).trans (by simp))
    ((vSemistarOperation R K).le_self 1)

/-- The divisorial semistar operation `vSemistarOperation R K` is a `(semi)star` operation. -/
theorem isSemistar_vSemistarOperation : (vSemistarOperation R K).IsSemistar :=
  vSemistarOperation_one_eq_one

/-- Every `(semi)star` operation (`s.IsSemistar`) is bounded above by `vSemistarOperation R K`. -/
theorem SemistarOperation.le_vSemistarOperation_of_isSemistar {s : SemistarOperation R K}
    (hs : s.IsSemistar) : s ≤ vSemistarOperation R K := fun E ↦ by
  change s E ≤ vSemistarOperation R K E; rw [vSemistarOperation_apply, vSemistarFun_def]
  refine le_iInf₂ fun x hx ↦ ?_
  calc s E ≤ s (x • (1 : Submodule R K)) := s.mono hx
    _ = x • s 1 := s.map_smul x 1
    _ = x • (1 : Submodule R K) := by rw [SemistarOperation.isSemistar_iff.mp hs]

/-- A semistar operation `s` is a `(semi)star` operation iff `s ≤ vSemistarOperation R K`. -/
theorem SemistarOperation.isSemistar_iff_le_vSemistarOperation {s : SemistarOperation R K} :
    s.IsSemistar ↔ s ≤ vSemistarOperation R K :=
  ⟨SemistarOperation.le_vSemistarOperation_of_isSemistar, fun h ↦
    le_antisymm ((h 1).trans_eq vSemistarOperation_one_eq_one) (s.le_self 1)⟩


end VSemistar

namespace SemistarOperation

section OfSubalgebra

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- The semistar operation induced by an overring `S : Subalgebra R K`, sending `E` to
`(Submodule.span S (E : Set K)).restrictScalars R`. -/
@[expose] def ofSubalgebra (S : Subalgebra R K) : SemistarOperation R K where
  toClosureOperator := ClosureOperator.mk'
    (fun E : Submodule R K ↦ (Submodule.span S (E : Set K)).restrictScalars R)
    (fun _ _ h x hx ↦ by
      change x ∈ Submodule.span S _ at hx; change x ∈ Submodule.span S _
      exact Submodule.span_mono (SetLike.coe_subset_coe.mpr h) hx)
    (fun _ _ hx ↦ Submodule.subset_span hx)
    (fun E ↦ by
      change (Submodule.span S ((Submodule.span S (E : Set K) : Set K))).restrictScalars R ≤ _
      rw [Submodule.span_eq])
  map_bot' := by
    change (Submodule.span S ((⊥ : Submodule R K) : Set K)).restrictScalars R = ⊥; simp
  map_smul' x E := by
    change (Submodule.span S ((x • E : Submodule R K) : Set K)).restrictScalars R =
      x • (Submodule.span S (E : Set K)).restrictScalars R
    rw [← restrictScalars_smul_subalgebra S, Submodule.smul_span, Submodule.coe_pointwise_smul]

theorem ofSubalgebra_def (S : Subalgebra R K) (E : Submodule R K) :
    ofSubalgebra S E = (Submodule.span S (E : Set K)).restrictScalars R := by rfl

@[simp, grind =] theorem ofSubalgebra_apply (S : Subalgebra R K) (E : Submodule R K) :
    ofSubalgebra S E = (Submodule.span S (E : Set K)).restrictScalars R := by rfl

/-- `ofSubalgebra S E` equals the submodule product `Subalgebra.toSubmodule S * E`. -/
theorem ofSubalgebra_apply_eq_mul (S : Subalgebra R K) (E : Submodule R K) :
    ofSubalgebra S E = Subalgebra.toSubmodule S * E := by
  refine le_antisymm ?_ (Submodule.mul_le.mpr fun a ha _ he ↦
      (Submodule.span S (E : Set K)).smul_mem ⟨a, ha⟩ (Submodule.subset_span he))
  intro x hx; change x ∈ Submodule.span S (E : Set K) at hx
  induction hx using Submodule.span_induction with
  | mem _ hy => simpa only [one_mul] using
      Submodule.mul_mem_mul (show (1 : K) ∈ Subalgebra.toSubmodule S from S.one_mem) hy
  | zero => exact (Subalgebra.toSubmodule S * E).zero_mem
  | add _ _ _ _ ha hb => exact (Subalgebra.toSubmodule S * E).add_mem ha hb
  | smul a y _ hy =>
    have hmem : (a : K) * y ∈ Subalgebra.toSubmodule S * (Subalgebra.toSubmodule S * E) :=
      Submodule.mul_mem_mul (a.property : (a : K) ∈ Subalgebra.toSubmodule S) hy
    have hle : Subalgebra.toSubmodule S * (Subalgebra.toSubmodule S * E) ≤
        Subalgebra.toSubmodule S * E := by
      rw [← mul_assoc]; gcongr; exact Submodule.mul_le.mpr fun _ hu _ hv ↦ S.mul_mem hu hv
    exact hle hmem

/-- Evaluating `ofSubalgebra S` at `1` yields `Subalgebra.toSubmodule S`. -/
@[grind =] theorem ofSubalgebra_one (S : Subalgebra R K) :
    ofSubalgebra S 1 = Subalgebra.toSubmodule S := by rw [ofSubalgebra_apply_eq_mul, mul_one]

@[simp, grind =] theorem oneSubalgebra_ofSubalgebra (S : Subalgebra R K) :
    (ofSubalgebra S).oneSubalgebra = S :=
  SetLike.ext fun x ↦ by rw [mem_oneSubalgebra_iff, ofSubalgebra_one, Subalgebra.mem_toSubmodule]

/-- `ofSubalgebra` is monotone in the overring `S`. -/
theorem ofSubalgebra_mono : Monotone (ofSubalgebra (R := R) (K := K)) := fun _ _ h E ↦ by
  change ofSubalgebra _ E ≤ ofSubalgebra _ E
  rw [ofSubalgebra_apply_eq_mul, ofSubalgebra_apply_eq_mul]; gcongr

@[simp] theorem ofSubalgebra_bot : (ofSubalgebra (⊥ : Subalgebra R K)) = ⊥ := by
  ext E : 1
  rw [ofSubalgebra_apply_eq_mul, Algebra.toSubmodule_bot, Submodule.one_mul, bot_apply]

@[simp] theorem ofSubalgebra_top : (ofSubalgebra (⊤ : Subalgebra R K)) = ⊤ := by
  ext E : 1; by_cases hE : E = ⊥
  · rw [hE, map_bot, map_bot]
  · rw [ofSubalgebra_apply_eq_mul, top_apply_of_ne_bot hE, Submodule.eq_top_iff']
    obtain ⟨y, hyE, hy0⟩ := E.exists_mem_ne_zero_of_ne_bot hE
    intro z; simpa [inv_mul_cancel_right₀ hy0] using Submodule.mul_mem_mul
      (Submodule.mem_top : z * y⁻¹ ∈ Subalgebra.toSubmodule (⊤ : Subalgebra R K)) hyE

end OfSubalgebra

section Finitary

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

private noncomputable def finitaryFun (s : SemistarOperation R K) (E : Submodule R K) :
    Submodule R K := ⨆ F : {F : Submodule R K // F ≤ E ∧ F.FG}, s F.val

private lemma finitaryFun_le (s : SemistarOperation R K) (E : Submodule R K) :
    finitaryFun s E ≤ s E := iSup_le fun F ↦ s.mono F.property.1

private lemma mem_finitaryFun_iff {s : SemistarOperation R K} {E : Submodule R K} {x : K} :
    x ∈ finitaryFun s E ↔ ∃ F : Submodule R K, F ≤ E ∧ F.FG ∧ x ∈ s F := by
  have : Nonempty {F : Submodule R K // F ≤ E ∧ F.FG} := ⟨⟨⊥, bot_le, Submodule.fg_bot⟩⟩
  have hdir : Directed (· ≤ ·) (fun F : {F : Submodule R K // F ≤ E ∧ F.FG} ↦ s F.val) := by
    rintro ⟨F₁, hF₁E, hFG₁⟩ ⟨F₂, hF₂E, hFG₂⟩
    exact ⟨⟨F₁ ⊔ F₂, sup_le hF₁E hF₂E, hFG₁.sup hFG₂⟩, s.mono le_sup_left, s.mono le_sup_right⟩
  rw [finitaryFun, Submodule.mem_iSup_of_directed _ hdir]
  exact ⟨fun ⟨F, hx⟩ ↦ ⟨F.val, F.property.1, F.property.2, hx⟩, fun ⟨F, hFE, hFG, hx⟩ ↦ ⟨⟨F, hFE,
    hFG⟩, hx⟩⟩

private lemma le_finitaryFun (s : SemistarOperation R K) (E : Submodule R K) :
    E ≤ finitaryFun s E := fun x hx ↦
  mem_finitaryFun_iff.mpr ⟨Submodule.span R {x},
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx), Submodule.fg_span_singleton x,
    s.le_self _ (Submodule.subset_span (Set.mem_singleton x))⟩

private lemma smul_finitaryFun_le (s : SemistarOperation R K) (c : K) (E : Submodule R K) :
    c • finitaryFun s E ≤ finitaryFun s (c • E) := by
  rintro _ ⟨z, hz, rfl⟩; obtain ⟨F, hFE, hFFG, hzF⟩ := mem_finitaryFun_iff.mp hz
  refine mem_finitaryFun_iff.mpr ⟨c • F, smul_mono_right c hFE, ?_, ?_⟩
  · rw [Submodule.pointwise_smul_def]; exact hFFG.map _
  · rw [s.map_smul]; exact Submodule.smul_mem_pointwise_smul z c (s F) hzF

omit [IsDomain R] [IsFractionRing R K] in
private lemma fg_finset_sup {α : Type*} (T : Finset α) (f : α → Submodule R K)
    (hf : ∀ a ∈ T, (f a).FG) : (T.sup f).FG := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact Submodule.fg_bot
  | insert a T _ ih =>
    rw [Finset.sup_insert]
    exact (hf a (Finset.mem_insert_self a T)).sup
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma exists_fg_le_map_span (s : SemistarOperation R K) {E F : Submodule R K}
    (hF : F.FG) (hmem : ∀ x ∈ F, x ∈ finitaryFun s E) :
    ∃ L₀ : Submodule R K, L₀ ≤ E ∧ L₀.FG ∧ F ≤ s L₀ := by
  classical
  obtain ⟨T, hT⟩ := hF
  choose L hLE hLFG htL using fun t : T ↦
    mem_finitaryFun_iff.mp (hmem t.val (hT ▸ Submodule.subset_span t.property))
  refine ⟨T.attach.sup L, Finset.sup_le fun t _ ↦ hLE t,
    fg_finset_sup T.attach L fun t _ ↦ hLFG t, ?_⟩
  rw [← hT, Submodule.span_le]
  exact fun y hy ↦ s.mono (Finset.le_sup (f := L) (Finset.mem_attach T ⟨y, hy⟩)) (htL ⟨y, hy⟩)

/-- The *finitary companion* $s_f$ of a semistar operation `s`, sending `E` to the supremum of
`s F` over all finitely generated $R$-submodules `F ≤ E`. -/
noncomputable def finitary (s : SemistarOperation R K) : SemistarOperation R K where
  toClosureOperator := ClosureOperator.mk' (finitaryFun s)
    (fun _ _ hE _ hx ↦ let ⟨F, hFE₁, hFG, hxF⟩ := mem_finitaryFun_iff.mp hx
      mem_finitaryFun_iff.mpr ⟨F, hFE₁.trans hE, hFG, hxF⟩)
    (le_finitaryFun s)
    (fun E x hx ↦ by
      obtain ⟨F, hFM, hFG, hxF⟩ := mem_finitaryFun_iff.mp hx
      obtain ⟨L₀, hL₀E, hL₀FG, hFL₀⟩ := exists_fg_le_map_span s hFG fun _ hy ↦ hFM hy
      exact mem_finitaryFun_iff.mpr ⟨L₀, hL₀E, hL₀FG, s.idempotent L₀ ▸ s.mono hFL₀ hxF⟩)
  map_bot' := le_bot_iff.mp ((finitaryFun_le s ⊥).trans_eq s.map_bot)
  map_smul' c E := by
    change finitaryFun s (c • E) = c • finitaryFun s E
    by_cases hc : c = 0
    · rw [hc, zero_smul, Submodule.zero_eq_bot, zero_smul, Submodule.zero_eq_bot]
      exact le_bot_iff.mp ((finitaryFun_le s ⊥).trans_eq s.map_bot)
    · refine le_antisymm ?_ (smul_finitaryFun_le s c E)
      have hinv := smul_finitaryFun_le s c⁻¹ (c • E)
      rw [← mul_smul, inv_mul_cancel₀ hc, one_smul] at hinv
      calc finitaryFun s (c • E) = c • (c⁻¹ • finitaryFun s (c • E)) := by
            rw [← mul_smul, mul_inv_cancel₀ hc, one_smul]
        _ ≤ c • finitaryFun s E := smul_mono_right c hinv

theorem finitary_apply (s : SemistarOperation R K) (E : Submodule R K) :
    s.finitary E = ⨆ F : {F : Submodule R K // F ≤ E ∧ F.FG}, s F.val := by rfl

/-- An element $x \in K$ belongs to `s.finitary E` iff $x \in s F$ for some FG $F \le E$. -/
theorem mem_finitary_iff {s : SemistarOperation R K} {E : Submodule R K} {x : K} :
    x ∈ s.finitary E ↔ ∃ F : Submodule R K, F ≤ E ∧ F.FG ∧ x ∈ s F := mem_finitaryFun_iff

/-- The finitary companion `s.finitary` is bounded above by `s`. -/
theorem finitary_le (s : SemistarOperation R K) : s.finitary ≤ s := fun E ↦ finitaryFun_le s E

/-- On any finitely generated submodule `E`, `s.finitary E` agrees with `s E`. -/
theorem finitary_apply_of_fg (s : SemistarOperation R K) {E : Submodule R K} (hE : E.FG) :
    s.finitary E = s E :=
  le_antisymm (s.finitary_le E) fun _ hx ↦ mem_finitary_iff.mpr ⟨E, le_rfl, hE, hx⟩

/-- Forming the finitary companion is idempotent: `s.finitary.finitary = s.finitary`. -/
@[simp, grind =] theorem finitary_finitary (s : SemistarOperation R K) :
    s.finitary.finitary = s.finitary := by
  ext E x; refine ⟨fun hx ↦ s.finitary.finitary_le E hx, fun hx ↦ ?_⟩
  obtain ⟨F, hFE, hFFG, hxF⟩ := mem_finitary_iff.mp hx
  exact mem_finitary_iff.mpr ⟨F, hFE, hFFG, by rwa [s.finitary_apply_of_fg hFFG]⟩

/-- The finitary-companion operator `s ↦ s.finitary` is monotone. -/
theorem finitary_mono : Monotone (finitary (R := R) (K := K)) := fun _ _ hs _ _ hx ↦
  let ⟨F, hFE, hFFG, hxF⟩ := mem_finitary_iff.mp hx
  mem_finitary_iff.mpr ⟨F, hFE, hFFG, hs F hxF⟩

/-- A semistar operation `s` is *finitary* (or *of finite type*) if `s.finitary = s`. -/
def IsFinitary (s : SemistarOperation R K) : Prop := s.finitary = s

theorem isFinitary_def (s : SemistarOperation R K) : s.IsFinitary ↔ s.finitary = s := Iff.rfl

@[simp, grind =] theorem isFinitary_iff {s : SemistarOperation R K} :
    s.IsFinitary ↔ s.finitary = s := Iff.rfl

/-- Every finitary companion `s.finitary` is finitary. -/
theorem isFinitary_finitary (s : SemistarOperation R K) : s.finitary.IsFinitary := by simp

/-- The trivial semistar operation $\bot = d$ is finitary. -/
theorem isFinitary_bot : (⊥ : SemistarOperation R K).IsFinitary := by
  rw [isFinitary_iff]; ext E : 1
  exact le_antisymm
    ((⊥ : SemistarOperation R K).finitary_le E) ((⊥ : SemistarOperation R K).finitary.le_self E)

/-- The top semistar operation $\top = e$ is finitary. -/
theorem isFinitary_top : (⊤ : SemistarOperation R K).IsFinitary := by
  rw [isFinitary_iff]; ext E x
  refine ⟨fun hx ↦ (⊤ : SemistarOperation R K).finitary_le E hx, fun hx ↦ ?_⟩
  by_cases hE : E = ⊥
  · rw [hE, map_bot, Submodule.mem_bot] at hx; rw [hx]
    exact ((⊤ : SemistarOperation R K).finitary E).zero_mem
  · obtain ⟨y, hyE, hy0⟩ := E.exists_mem_ne_zero_of_ne_bot hE
    refine mem_finitary_iff.mpr ⟨Submodule.span R {y},
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hyE), Submodule.fg_span_singleton y, ?_⟩
    rw [top_apply_of_ne_bot ((Submodule.ne_bot_iff _).mpr ⟨y, Submodule.subset_span rfl, hy0⟩)]
    exact Submodule.mem_top

/-- Every overring semistar operation `ofSubalgebra S` is finitary. -/
theorem isFinitary_ofSubalgebra (S : Subalgebra R K) : (ofSubalgebra S).IsFinitary := by
  rw [isFinitary_iff]; ext E x
  refine ⟨fun hx ↦ (ofSubalgebra S).finitary_le E hx, fun hx ↦ ?_⟩
  rw [ofSubalgebra_apply, Submodule.restrictScalars_mem,
    Submodule.mem_span_iff_exists_finset_subset] at hx
  obtain ⟨f, T, hTE, hsupp, rfl⟩ := hx
  refine mem_finitary_iff.mpr ⟨Submodule.span R (T : Set K), Submodule.span_le.mpr hTE,
    ⟨T, rfl⟩, ?_⟩
  rw [ofSubalgebra_apply, Submodule.restrictScalars_mem,
    Submodule.mem_span_iff_exists_finset_subset]
  exact ⟨f, T, Submodule.subset_span, hsupp, rfl⟩

/-- The finitary companion of a `(semi)star` operation is again a `(semi)star` operation. -/
theorem IsSemistar.finitary {s : SemistarOperation R K} (hs : s.IsSemistar) :
    s.finitary.IsSemistar := by
  rw [isSemistar_iff] at hs ⊢
  exact le_antisymm ((s.finitary_le 1).trans_eq hs) (s.finitary.le_self 1)

/-- Over a Noetherian domain $R$, `s.finitary E = s E` on every fractional submodule `E`. -/
theorem finitary_apply_of_isFractional [IsNoetherianRing R] (s : SemistarOperation R K)
    {E : Submodule R K} (hE : IsFractional R⁰ E) : s.finitary E = s E :=
  s.finitary_apply_of_fg (FractionalIdeal.fg_of_isNoetherianRing le_rfl ⟨E, hE⟩)

/-- Over a Noetherian domain $R$, `s.finitary` agrees with `s` on `Submodule.map f I`. -/
theorem finitary_map_of_isNoetherianRing [IsNoetherianRing R] (s : SemistarOperation R K)
    (I : Ideal R) :
    s.finitary (Submodule.map (Algebra.linearMap R K) I) =
      s (Submodule.map (Algebra.linearMap R K) I) :=
  s.finitary_apply_of_fg (Submodule.FG.map _ (Ideal.fg_of_isNoetherianRing I))

/-- A finitary semistar operation commutes with directed suprema of nonempty families. -/
theorem iSup_apply_of_directed {s : SemistarOperation R K} (hs : s.IsFinitary)
    {ι : Type*} [Nonempty ι] {E : ι → Submodule R K} (hdir : Directed (· ≤ ·) E) :
    s (⨆ i, E i) = ⨆ i, s (E i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ s.mono (le_iSup E i))
  intro x hx; rw [← isFinitary_iff.mp hs] at hx
  obtain ⟨F, hFE, ⟨T, hT⟩, hxF⟩ := mem_finitary_iff.mp hx; classical
  choose f hf using fun t : T ↦
    (Submodule.mem_iSup_of_directed E hdir).mp (hFE (hT ▸ Submodule.subset_span t.property))
  obtain ⟨i₀, hi₀⟩ := hdir.finset_le (T.attach.image f)
  have hFi₀ : F ≤ E i₀ := by
    rw [← hT, Submodule.span_le]
    exact fun t ht ↦ hi₀ _ (Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach T _, rfl⟩)
      (hf ⟨t, ht⟩)
  exact Submodule.mem_iSup_of_mem i₀ (s.mono hFi₀ hxF)

/-- A finitary semistar operation commutes with nonempty directed suprema of sets of submodules. -/
theorem sSup_apply_of_directedOn {s : SemistarOperation R K} (hs : s.IsFinitary)
    {c : Set (Submodule R K)} (hc : c.Nonempty) (hdir : DirectedOn (· ≤ ·) c) :
    s (sSup c) = ⨆ E ∈ c, s E := by
  have : Nonempty c := hc.to_subtype
  rw [sSup_eq_iSup', iSup_apply_of_directed hs hdir.directed_val, iSup_subtype']

/-- A finitary semistar operation commutes with chain suprema of nonempty indexed families. -/
theorem iSup_apply_of_isChain {s : SemistarOperation R K} (hs : s.IsFinitary)
    {ι : Type*} [Nonempty ι] {E : ι → Submodule R K} (hch : ∀ i j, E i ≤ E j ∨ E j ≤ E i) :
    s (⨆ i, E i) = ⨆ i, s (E i) :=
  iSup_apply_of_directed hs fun i j ↦
    (hch i j).elim (fun h ↦ ⟨j, h, le_rfl⟩) (fun h ↦ ⟨i, le_rfl, h⟩)

/-- A finitary semistar operation commutes with nonempty chain suprema of sets of submodules. -/
theorem sSup_apply_of_isChain {s : SemistarOperation R K} (hs : s.IsFinitary)
    {c : Set (Submodule R K)} (hc : c.Nonempty) (hch : IsChain (· ≤ ·) c) :
    s (sSup c) = ⨆ E ∈ c, s E := sSup_apply_of_directedOn hs hc hch.directedOn

end Finitary

end SemistarOperation

section TOperation

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

variable (R K) in
/-- The *$t$-semistar operation* on `Submodule R K` is `(vSemistarOperation R K).finitary`. -/
noncomputable def tSemistarOperation : SemistarOperation R K := (vSemistarOperation R K).finitary

variable (R K) in
theorem tSemistarOperation_def :
    tSemistarOperation R K = (vSemistarOperation R K).finitary := by rfl

/-- The $t$-semistar operation `PaperLib.RingTheory.tSemistarOperation R K` is finitary. -/
theorem isFinitary_tSemistarOperation : (tSemistarOperation R K).IsFinitary :=
  (vSemistarOperation R K).isFinitary_finitary

/-- The $t$-semistar operation `PaperLib.RingTheory.tSemistarOperation R K` is a `(semi)star`
operation. -/
theorem isSemistar_tSemistarOperation : (tSemistarOperation R K).IsSemistar :=
  isSemistar_vSemistarOperation.finitary


end TOperation

namespace SemistarOperation

section StabilityAndFiniteness

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- A semistar operation `s` is *stable* if `s (E ⊓ F) = s E ⊓ s F` for all `E, F`. -/
def IsStable (s : SemistarOperation R K) : Prop := ∀ E F : Submodule R K, s (E ⊓ F) = s E ⊓ s F

theorem isStable_def (s : SemistarOperation R K) :
    s.IsStable ↔ ∀ E F : Submodule R K, s (E ⊓ F) = s E ⊓ s F := Iff.rfl

theorem isStable_iff {s : SemistarOperation R K} :
    s.IsStable ↔ ∀ E F : Submodule R K, s (E ⊓ F) = s E ⊓ s F := Iff.rfl

/-- The trivial semistar operation $\bot = d$ is stable. -/
theorem isStable_bot : (⊥ : SemistarOperation R K).IsStable := fun E F ↦ by simp

/-- The top semistar operation $\top = e$ is stable. -/
theorem isStable_top : (⊤ : SemistarOperation R K).IsStable := fun E F ↦ by
  by_cases hEF : E ⊓ F = ⊥
  · rw [hEF, map_bot]
    rcases (inf_eq_bot_iff_of_isFractionRing E F).mp hEF with rfl | rfl <;> simp
  · have hE : E ≠ ⊥ := fun h0 ↦ hEF (by rw [h0, bot_inf_eq])
    have hF : F ≠ ⊥ := fun h0 ↦ hEF (by rw [h0, inf_bot_eq])
    rw [top_apply_of_ne_bot hEF, top_apply_of_ne_bot hE, top_apply_of_ne_bot hF, top_inf_eq]

/-- A submodule `E` is *$\star$-finite* if `s E = s F` for some FG submodule `F`. -/
def IsSemistarFinite (s : SemistarOperation R K) (E : Submodule R K) : Prop :=
  ∃ F : Submodule R K, F.FG ∧ s E = s F

theorem isSemistarFinite_def (s : SemistarOperation R K) (E : Submodule R K) :
    s.IsSemistarFinite E ↔ ∃ F : Submodule R K, F.FG ∧ s E = s F := Iff.rfl

theorem isSemistarFinite_iff {s : SemistarOperation R K} {E : Submodule R K} :
    s.IsSemistarFinite E ↔ ∃ F : Submodule R K, F.FG ∧ s E = s F := Iff.rfl

/-- Every finitely generated submodule is $\star$-finite. -/
theorem IsSemistarFinite.of_fg (s : SemistarOperation R K) {E : Submodule R K} (hE : E.FG) :
    s.IsSemistarFinite E := ⟨E, hE, rfl⟩

/-- For finitary `s`, `E` is $\star$-finite iff `s E = s F` for some FG `F ≤ E`. -/
theorem isSemistarFinite_iff_exists_fg_le {s : SemistarOperation R K} (hs : s.IsFinitary)
    {E : Submodule R K} :
    s.IsSemistarFinite E ↔ ∃ F : Submodule R K, F ≤ E ∧ F.FG ∧ s E = s F := by
  refine ⟨fun ⟨F, hFG, hEF⟩ ↦ ?_, fun ⟨F, _, hFG, hEF⟩ ↦ ⟨F, hFG, hEF⟩⟩
  obtain ⟨L₀, hL₀E, hL₀FG, hFL₀⟩ := exists_fg_le_map_span s hFG fun x hx ↦ by
    change x ∈ s.finitary E; rw [isFinitary_iff.mp hs, hEF]; exact s.le_self F hx
  exact ⟨L₀, hL₀E, hL₀FG, le_antisymm ((hEF ▸ s.mono hFL₀).trans_eq (s.idempotent L₀))
    (s.mono hL₀E)⟩

omit [IsDomain R] [IsFractionRing R K] in
private lemma exists_ideal_fg_le_map_eq {I : Ideal R} {F : Submodule R K}
    (hFI : F ≤ Submodule.map (Algebra.linearMap R K) I) (hFG : F.FG) :
    ∃ J : Ideal R, J.FG ∧ J ≤ I ∧ Submodule.map (Algebra.linearMap R K) J = F := by
  classical
  obtain ⟨U, hU⟩ := hFG
  choose r hrI hrU using fun u : U ↦
    Submodule.mem_map.mp (hFI (hU ▸ Submodule.subset_span u.property))
  let T : Finset R := U.attach.image r
  refine ⟨Ideal.span (T : Set R), ⟨T, rfl⟩, Ideal.span_le.mpr ?_, ?_⟩
  · intro a ha; rw [Finset.mem_coe, Finset.mem_image] at ha; obtain ⟨u, _, rfl⟩ := ha; exact hrI u
  · rw [← hU, Submodule.map_span]; congr 1; ext y; constructor
    · rintro ⟨a, ha, rfl⟩; rw [Finset.mem_coe, Finset.mem_image] at ha
      obtain ⟨u, _, rfl⟩ := ha; rw [hrU u]; exact u.property
    · exact fun hy ↦ ⟨r ⟨y, hy⟩, Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach U _, rfl⟩), hrU ⟨y, hy⟩⟩

/-- For finitary `s` and `I : Ideal R`, `Submodule.map f I` is $\star$-finite iff
`s (Submodule.map f I) = s (Submodule.map f J)` for some finitely generated `J ≤ I`. -/
theorem isSemistarFinite_map_iff_exists_ideal_fg_le {s : SemistarOperation R K}
    (hs : s.IsFinitary) (I : Ideal R) :
    s.IsSemistarFinite (Submodule.map (Algebra.linearMap R K) I) ↔
      ∃ J : Ideal R, J.FG ∧ J ≤ I ∧
        s (Submodule.map (Algebra.linearMap R K) I) =
          s (Submodule.map (Algebra.linearMap R K) J) := by
  rw [isSemistarFinite_iff_exists_fg_le hs]
  refine ⟨?_, fun ⟨J, hJFG, hJI, hEq⟩ ↦
    ⟨Submodule.map (Algebra.linearMap R K) J, Submodule.map_mono hJI,
      Submodule.FG.map _ hJFG, hEq⟩⟩
  rintro ⟨F, hFI, hFFG, hEq⟩
  obtain ⟨J, hJFG, hJI, hJmap⟩ := exists_ideal_fg_le_map_eq hFI hFFG
  exact ⟨J, hJFG, hJI, hJmap ▸ hEq⟩

end StabilityAndFiniteness

section QuasiIdealsAndMinimalPrimes

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- The *ideal closure* of `I : Ideal R` under `s`: `(s (Submodule.map f I)).comap f`. -/
@[expose] def idealClosure (s : SemistarOperation R K) (I : Ideal R) : Ideal R :=
  (s (Submodule.map (Algebra.linearMap R K) I)).comap (Algebra.linearMap R K)

theorem idealClosure_def (s : SemistarOperation R K) (I : Ideal R) :
    s.idealClosure I =
      (s (Submodule.map (Algebra.linearMap R K) I)).comap (Algebra.linearMap R K) := by rfl

@[simp, grind =] theorem mem_idealClosure_iff {s : SemistarOperation R K} {I : Ideal R} {r : R} :
    r ∈ s.idealClosure I ↔
      algebraMap R K r ∈ s (Submodule.map (Algebra.linearMap R K) I) := Iff.rfl

/-- Every ideal `I` is contained in its ideal closure `s.idealClosure I`. -/
theorem le_idealClosure (s : SemistarOperation R K) (I : Ideal R) : I ≤ s.idealClosure I :=
  fun _ hr ↦ s.le_self _ (Submodule.mem_map_of_mem hr)

/-- Ideal closure `s.idealClosure` is monotone on `Ideal R`. -/
theorem idealClosure_mono (s : SemistarOperation R K) : Monotone s.idealClosure :=
  fun _ _ h ↦ Submodule.comap_mono (s.mono (Submodule.map_mono h))

/-- Applying `s` to `Submodule.map f (s.idealClosure I)` recovers `s (Submodule.map f I)`. -/
theorem map_idealClosure_apply (s : SemistarOperation R K) (I : Ideal R) :
    s (Submodule.map (Algebra.linearMap R K) (s.idealClosure I)) =
      s (Submodule.map (Algebra.linearMap R K) I) :=
  le_antisymm
    ((s.mono (Submodule.map_comap_le (Algebra.linearMap R K) _)).trans_eq (s.idempotent _))
    (s.mono (Submodule.map_mono (s.le_idealClosure I)))

@[simp, grind =] theorem idealClosure_idealClosure (s : SemistarOperation R K) (I : Ideal R) :
    s.idealClosure (s.idealClosure I) = s.idealClosure I := by
  rw [idealClosure_def, s.map_idealClosure_apply, ← idealClosure_def]

@[simp, grind =] theorem idealClosure_bot (s : SemistarOperation R K) : s.idealClosure ⊥ = ⊥ := by
  rw [idealClosure_def, Submodule.map_bot, s.map_bot]
  exact (Submodule.eq_bot_iff _).mpr fun r hr ↦ IsFractionRing.injective R K (by
    simpa only [Submodule.mem_comap, Submodule.mem_bot, Algebra.linearMap_apply, _root_.map_zero]
      using hr)

@[simp, grind =] theorem idealClosure_top (s : SemistarOperation R K) : s.idealClosure ⊤ = ⊤ :=
  top_le_iff.mp (s.le_idealClosure ⊤)

/-- For finitary `s`, `s.idealClosure` commutes with nonempty directed suprema of ideals. -/
theorem idealClosure_iSup_of_directed {s : SemistarOperation R K} (hs : s.IsFinitary)
    {ι : Type*} [Nonempty ι] {I : ι → Ideal R} (hdir : Directed (· ≤ ·) I) :
    s.idealClosure (⨆ i, I i) = ⨆ i, s.idealClosure (I i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ s.idealClosure_mono (le_iSup I i))
  intro r hr
  have hdirM : Directed (· ≤ ·) fun i ↦ Submodule.map (Algebra.linearMap R K) (I i) :=
    hdir.mono_comp (· ≤ ·) fun _ _ h ↦ Submodule.map_mono h
  rw [mem_idealClosure_iff, Submodule.map_iSup, iSup_apply_of_directed hs hdirM] at hr
  obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed _
    (hdirM.mono_comp (· ≤ ·) fun _ _ h ↦ s.mono h)).mp hr
  exact Submodule.mem_iSup_of_mem i hi

/-- For every ideal `I : Ideal R`, `s (Submodule.map (Algebra.linearMap R K) I) ≤ s 1`. -/
theorem map_ideal_le_map_one (s : SemistarOperation R K) (I : Ideal R) :
    s (Submodule.map (Algebra.linearMap R K) I) ≤ s 1 :=
  s.mono ((Submodule.map_mono le_top).trans_eq
    (by rw [Submodule.map_top, Submodule.one_eq_range]))

/-- For every ideal `I`, `s (Submodule.map f I)` is closed under `s.oneSubalgebra` multiplication.
-/
theorem map_ideal_isIdeal_oneSubalgebra (s : SemistarOperation R K) (I : Ideal R) :
    ∀ ⦃a : K⦄, a ∈ s.oneSubalgebra →
      ∀ ⦃x : K⦄, x ∈ s (Submodule.map (Algebra.linearMap R K) I) →
        a * x ∈ s (Submodule.map (Algebra.linearMap R K) I) := fun _ ha _ hx ↦ by
  rw [← s.oneSubalgebra_toSubmodule_mul_map]; exact Submodule.mul_mem_mul ha hx

/-- An ideal `I : Ideal R` is a *quasi-$\star$-ideal* if `s.idealClosure I = I`. -/
def IsQuasiIdeal (s : SemistarOperation R K) (I : Ideal R) : Prop := s.idealClosure I = I

theorem isQuasiIdeal_def (s : SemistarOperation R K) (I : Ideal R) :
    s.IsQuasiIdeal I ↔ s.idealClosure I = I := Iff.rfl

@[simp, grind =] theorem isQuasiIdeal_iff {s : SemistarOperation R K} {I : Ideal R} :
    s.IsQuasiIdeal I ↔ s.idealClosure I = I := Iff.rfl

theorem isQuasiIdeal_iff_le {s : SemistarOperation R K} {I : Ideal R} :
    s.IsQuasiIdeal I ↔ s.idealClosure I ≤ I :=
  ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (s.le_idealClosure I)⟩

/-- For every ideal `I : Ideal R`, `s.idealClosure I` is a quasi-$\star$-ideal. -/
theorem idealClosure_isQuasiIdeal (s : SemistarOperation R K) (I : Ideal R) :
    s.IsQuasiIdeal (s.idealClosure I) := s.idealClosure_idealClosure I

/-- The zero ideal `⊥` is always a quasi-$\star$-ideal. -/
theorem isQuasiIdeal_bot (s : SemistarOperation R K) : s.IsQuasiIdeal ⊥ := s.idealClosure_bot

/-- The unit ideal `⊤` is always a quasi-$\star$-ideal. -/
theorem isQuasiIdeal_top (s : SemistarOperation R K) : s.IsQuasiIdeal ⊤ := s.idealClosure_top

/-- An arbitrary intersection of quasi-$\star$-ideals is a quasi-$\star$-ideal. -/
theorem IsQuasiIdeal.sInf {s : SemistarOperation R K} {S : Set (Ideal R)}
    (hS : ∀ I ∈ S, s.IsQuasiIdeal I) : s.IsQuasiIdeal (sInf S) :=
  isQuasiIdeal_iff_le.mpr <| le_sInf fun I hI ↦
    (s.idealClosure_mono (sInf_le hI)).trans_eq (hS I hI)

/-- An indexed infimum of quasi-$\star$-ideals is a quasi-$\star$-ideal. -/
theorem IsQuasiIdeal.iInf {s : SemistarOperation R K} {ι : Sort*} {I : ι → Ideal R}
    (hI : ∀ i, s.IsQuasiIdeal (I i)) : s.IsQuasiIdeal (⨅ i, I i) :=
  IsQuasiIdeal.sInf (Set.forall_mem_range.mpr hI)

/-- The binary intersection of two quasi-$\star$-ideals is a quasi-$\star$-ideal. -/
theorem IsQuasiIdeal.inf {s : SemistarOperation R K} {I J : Ideal R}
    (hI : s.IsQuasiIdeal I) (hJ : s.IsQuasiIdeal J) : s.IsQuasiIdeal (I ⊓ J) :=
  isQuasiIdeal_iff_le.mpr <| le_inf
    ((s.idealClosure_mono inf_le_left).trans_eq hI) ((s.idealClosure_mono inf_le_right).trans_eq hJ)

/-- For finitary `s`, the supremum of a nonempty directed family of quasi-$\star$-ideals is a
quasi-$\star$-ideal. -/
theorem IsQuasiIdeal.iSup_of_directed {s : SemistarOperation R K} (hs : s.IsFinitary)
    {ι : Type*} [Nonempty ι] {I : ι → Ideal R} (hdir : Directed (· ≤ ·) I)
    (hI : ∀ i, s.IsQuasiIdeal (I i)) : s.IsQuasiIdeal (⨆ i, I i) := by
  rw [isQuasiIdeal_iff, idealClosure_iSup_of_directed hs hdir]
  exact iSup_congr fun i ↦ isQuasiIdeal_iff.mp (hI i)

/-- For finitary `s`, the supremum of a nonempty chain of quasi-$\star$-ideals is closed. -/
theorem IsQuasiIdeal.sSup_of_isChain {s : SemistarOperation R K} (hs : s.IsFinitary)
    {c : Set (Ideal R)} (hc : c.Nonempty) (hch : IsChain (· ≤ ·) c)
    (hcq : ∀ I ∈ c, s.IsQuasiIdeal I) : s.IsQuasiIdeal (sSup c) := by
  have : Nonempty c := hc.to_subtype; rw [sSup_eq_iSup']
  exact IsQuasiIdeal.iSup_of_directed hs hch.directedOn.directed_val fun I ↦ hcq I.val I.property

/-- Over a Noetherian domain `R`, `s.finitary.idealClosure` agrees with `s.idealClosure`. -/
theorem idealClosure_finitary_eq_of_isNoetherianRing [IsNoetherianRing R]
    (s : SemistarOperation R K) (I : Ideal R) :
    s.finitary.idealClosure I = s.idealClosure I := by
  ext r; rw [mem_idealClosure_iff, mem_idealClosure_iff, s.finitary_map_of_isNoetherianRing]

/-- A prime ideal `P : Ideal R` that is also a quasi-$\star$-ideal is a *quasi-$\star$-prime*. -/
def IsQuasiPrime (s : SemistarOperation R K) (P : Ideal R) : Prop := P.IsPrime ∧ s.IsQuasiIdeal P

theorem isQuasiPrime_def (s : SemistarOperation R K) (P : Ideal R) :
    s.IsQuasiPrime P ↔ P.IsPrime ∧ s.IsQuasiIdeal P := Iff.rfl

@[grind =] theorem isQuasiPrime_iff {s : SemistarOperation R K} {P : Ideal R} :
    s.IsQuasiPrime P ↔ P.IsPrime ∧ s.IsQuasiIdeal P := Iff.rfl

/-- The set of *minimal quasi-$\star$-primes* over an ideal `I : Ideal R`. -/
def semistarMinimalPrimes (s : SemistarOperation R K) (I : Ideal R) : Set (Ideal R) :=
  { P | Minimal (fun Q ↦ Q.IsPrime ∧ s.IsQuasiIdeal Q ∧ I ≤ Q) P }

theorem semistarMinimalPrimes_def (s : SemistarOperation R K) (I : Ideal R) :
    s.semistarMinimalPrimes I =
      { P | Minimal (fun Q ↦ Q.IsPrime ∧ s.IsQuasiIdeal Q ∧ I ≤ Q) P } := by rfl

@[simp, grind =] theorem mem_semistarMinimalPrimes_iff {s : SemistarOperation R K}
    {I P : Ideal R} :
    P ∈ s.semistarMinimalPrimes I ↔
      Minimal (fun Q ↦ Q.IsPrime ∧ s.IsQuasiIdeal Q ∧ I ≤ Q) P := Iff.rfl

omit [IsDomain R] in
private lemma exists_notMem_mul_span_pow_le {I P : Ideal R} (hP : P ∈ I.minimalPrimes)
    (T : Finset R) (hTP : (T : Set R) ⊆ P) :
    ∃ b ∉ P, ∃ n : ℕ, 0 < n ∧ Ideal.span {b} * Ideal.span (T : Set R) ^ n ≤ I := by
  classical
  have hPprime : P.IsPrime := hP.isPrime
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨1, fun h1 ↦ hPprime.ne_top ((Ideal.eq_top_iff_one P).mpr h1), 1, Nat.one_pos, by simp⟩
  | @insert a T ha ih =>
    have haP : a ∈ P := hTP (Finset.mem_coe.mpr (Finset.mem_insert_self a T))
    obtain ⟨b₁, hb₁, n₁, hn₁, hb₁le⟩ := ih fun y hy ↦
      hTP (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hy)))
    have hrad := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes
      (A := Localization.AtPrime P) P I hP
    obtain ⟨k, hk⟩ := show algebraMap R (Localization.AtPrime P) a ∈
        (I.map (algebraMap R (Localization.AtPrime P))).radical from
      hrad ▸ Ideal.mem_map_of_mem _ haP
    rw [← _root_.map_pow, IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl] at hk
    obtain ⟨b₂, hb₂, hb₂mul⟩ := hk
    have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hb₂ <|
      hP.le (by simpa only [hk0, pow_zero, mul_one] using hb₂mul)
    have hba : Ideal.span {b₂} * Ideal.span {a} ^ k ≤ I := by
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton,
        Ideal.span_singleton_le_iff_mem]
      exact hb₂mul
    refine ⟨b₁ * b₂, fun hm ↦ (hPprime.mem_or_mem hm).elim hb₁ hb₂, k + n₁, by omega, ?_⟩
    rw [Finset.coe_insert, Ideal.span_insert, ← Ideal.span_singleton_mul_span_singleton]
    calc (Ideal.span {b₁} * Ideal.span {b₂}) * (Ideal.span {a} ⊔ Ideal.span (T : Set R)) ^ (k + n₁)
        ≤ (Ideal.span {b₁} * Ideal.span {b₂}) *
          (Ideal.span {a} ^ k ⊔ Ideal.span (T : Set R) ^ n₁) := by
          gcongr; exact Ideal.sup_pow_add_le_pow_sup_pow
      _ = Ideal.span {b₁} * (Ideal.span {b₂} * Ideal.span {a} ^ k) ⊔
            Ideal.span {b₂} * (Ideal.span {b₁} * Ideal.span (T : Set R) ^ n₁) := by
          rw [Ideal.mul_sup]; ac_rfl
      _ ≤ Ideal.span {b₁} * I ⊔ Ideal.span {b₂} * I := by gcongr
      _ ≤ I := sup_le Ideal.mul_le_right Ideal.mul_le_right

/-- **El Baghdadi–Fontana minimal-prime quasi-closedness**: for finitary `s`, every minimal prime
over a quasi-$\star$-ideal `I` is a quasi-$\star$-ideal. -/
theorem IsQuasiIdeal.of_mem_minimalPrimes {s : SemistarOperation R K} (hs : s.IsFinitary)
    {I : Ideal R} (hI : s.IsQuasiIdeal I) {P : Ideal R} (hP : P ∈ I.minimalPrimes) :
    s.IsQuasiIdeal P := by
  classical
  refine isQuasiIdeal_iff_le.mpr fun x hx ↦ ?_
  have hx' : Algebra.linearMap R K x ∈ s.finitary (Submodule.map (Algebra.linearMap R K) P) := by
    rwa [isFinitary_iff.mp hs]
  obtain ⟨F, hFP, hFFG, hxF⟩ := mem_finitary_iff.mp hx'
  obtain ⟨J, ⟨T, hT⟩, hJP, hJmap⟩ := exists_ideal_fg_le_map_eq hFP hFFG
  obtain ⟨b, hbP, n, _, hbn⟩ := exists_notMem_mul_span_pow_le hP T
    (by rw [← hT] at hJP; exact fun y hy ↦ hJP (Ideal.subset_span hy))
  have hpowmap : (Submodule.map (Algebra.linearMap R K) J) ^ n =
      Submodule.map (Algebra.linearMap R K) (J ^ n) :=
    (Submodule.map_pow J (Algebra.ofId R K) n).symm
  have hspan : Submodule.span R {Algebra.linearMap R K b} =
      Submodule.map (Algebra.linearMap R K) (Ideal.span {b}) := by
    rw [Ideal.span, Submodule.map_span, Set.image_singleton]
  have hmulmap : Submodule.map (Algebra.linearMap R K) (Ideal.span {b}) *
      Submodule.map (Algebra.linearMap R K) (J ^ n) =
      Submodule.map (Algebra.linearMap R K) (Ideal.span {b} * J ^ n) :=
    (Submodule.map_mul (Ideal.span {b}) (J ^ n) (Algebra.ofId R K)).symm
  have hsmul : Algebra.linearMap R K b • (Algebra.linearMap R K x) ^ n ∈
      s (Submodule.map (Algebra.linearMap R K) (Ideal.span {b} * J ^ n)) := by
    have hpow := Submodule.pow_mem_pow _ (hJmap ▸ hxF) n
    have hmem : Algebra.linearMap R K b • (Algebra.linearMap R K x) ^ n ∈
        Algebra.linearMap R K b • s ((Submodule.map (Algebra.linearMap R K) J) ^ n) := by
      rw [← s.map_pow]
      exact smul_mono_right _ (s.le_self _) (Submodule.smul_mem_pointwise_smul _ _ _ hpow)
    rwa [← s.map_smul, ← Submodule.span_singleton_mul, hpowmap, hspan, hmulmap] at hmem
  have hbx_mem : b * x ^ n ∈ I := by
    rw [← isQuasiIdeal_iff.mp hI, mem_idealClosure_iff]
    have hbx : algebraMap R K (b * x ^ n) =
        Algebra.linearMap R K b • (Algebra.linearMap R K x) ^ n := by
      simp only [Algebra.linearMap_apply, _root_.map_mul, _root_.map_pow, smul_eq_mul]
    rw [hbx]; rw [← hT] at hsmul; exact s.mono (Submodule.map_mono hbn) hsmul
  exact hP.isPrime.mem_of_pow_mem n ((hP.isPrime.mem_or_mem (hP.le hbx_mem)).resolve_left hbP)

/-- **Fontana–Huckaba stability lemma**: if `s` is stable and `Q ≤ P` are prime ideals with
`P` a quasi-$\star$-ideal, then `Q` is also a quasi-$\star$-ideal. -/
theorem IsQuasiIdeal.of_le_isPrime_of_isStable {s : SemistarOperation R K} (hs : s.IsStable)
    {Q P : Ideal R} (hQ : Q.IsPrime) (hP : P.IsPrime) (hPq : s.IsQuasiIdeal P) (hQP : Q ≤ P) :
    s.IsQuasiIdeal Q := by
  refine isQuasiIdeal_iff_le.mpr fun x hx ↦ ?_; by_contra hxQ
  let f := Algebra.linearMap R K; let E : Submodule R K := Submodule.map f Q
  let F : Submodule R K := f x • (1 : Submodule R K)
  have hEF : E ⊓ F = f x • E := by
    refine le_antisymm ?_ (le_inf ?_ ?_)
    · rintro z ⟨hzE, hzF⟩; obtain ⟨q, hqQ, hfq⟩ := Submodule.mem_map.mp hzE
      obtain ⟨u, hu1, hxu⟩ := (Submodule.mem_smul_pointwise_iff_exists z (f x) 1).mp hzF
      obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hu1
      have hmul : q = x * r := IsFractionRing.injective R K (by
        calc algebraMap R K q = z := hfq
          _ = f x • f r := hxu.symm
          _ = algebraMap R K (x * r) := by simp [f, smul_eq_mul])
      have hrQ : r ∈ Q := (hQ.mem_or_mem (hmul ▸ hqQ)).resolve_left hxQ
      exact hxu ▸ Submodule.smul_mem_pointwise_smul (f r) (f x) E (Submodule.mem_map_of_mem hrQ)
    · rintro _ ⟨y, hyE, rfl⟩; obtain ⟨q, hqQ, rfl⟩ := Submodule.mem_map.mp hyE
      have hxq : DistribSMul.toLinearMap R K (f x) (f q) = f (x * q) := by simp [f, smul_eq_mul]
      rw [hxq]; exact Submodule.mem_map_of_mem (Q.mul_mem_left x hqQ)
    · refine smul_mono_right (f x) ?_
      calc E ≤ Submodule.map f (⊤ : Ideal R) := Submodule.map_mono le_top
        _ = 1 := by rw [Submodule.map_top, Submodule.one_eq_range]
  have hfx0 : f x ≠ 0 := fun h0 ↦ hxQ <|
    (IsFractionRing.injective R K (by simpa [f] using h0)) ▸ Q.zero_mem
  have hfx_in : f x ∈ f x • s E := by
    have hmem2 : f x ∈ s F := by
      rw [s.map_smul]; simpa only [smul_eq_mul, mul_one] using
        Submodule.smul_mem_pointwise_smul 1 (f x) (s 1) (s.le_self 1 (Submodule.one_le.mp le_rfl))
    have hmemInf : f x ∈ s (E ⊓ F) := by rw [hs E F]; exact ⟨hx, hmem2⟩
    rwa [hEF, s.map_smul] at hmemInf
  obtain ⟨y, hyE, hyx⟩ := (Submodule.mem_smul_pointwise_iff_exists (f x) (f x) (s E)).mp hfx_in
  have hy1 : y = 1 := mul_left_cancel₀ hfx0 <| by
    simpa [smul_eq_mul] using hyx.trans (mul_one _).symm
  have h1P : (1 : R) ∈ P := by
    rw [← isQuasiIdeal_iff.mp hPq, mem_idealClosure_iff, _root_.map_one]
    exact s.mono (Submodule.map_mono hQP) (hy1 ▸ hyE)
  exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr h1P)

/-- When `s` is finitary, `s.semistarMinimalPrimes I = (s.idealClosure I).minimalPrimes`. -/
theorem semistarMinimalPrimes_eq_minimalPrimes_idealClosure_of_isFinitary
    {s : SemistarOperation R K} (hs : s.IsFinitary) (I : Ideal R) :
    s.semistarMinimalPrimes I = (s.idealClosure I).minimalPrimes := by
  ext P; simp only [mem_semistarMinimalPrimes_iff]
  constructor
  · rintro ⟨⟨hPp, hPq, hIP⟩, hmin⟩
    refine ⟨⟨hPp, (s.idealClosure_mono hIP).trans_eq (isQuasiIdeal_iff.mp hPq)⟩,
      fun Q ⟨_, hJQ⟩ hQP ↦ ?_⟩
    obtain ⟨Q₀, hQ₀, hQ₀Q⟩ := Ideal.exists_minimalPrimes_le (J := Q) hJQ
    exact (hmin ⟨hQ₀.isPrime, IsQuasiIdeal.of_mem_minimalPrimes hs (s.idealClosure_isQuasiIdeal I)
      hQ₀, (s.le_idealClosure I).trans hQ₀.le⟩ (hQ₀Q.trans hQP)).trans hQ₀Q
  · intro hP
    refine ⟨⟨hP.isPrime, IsQuasiIdeal.of_mem_minimalPrimes hs (s.idealClosure_isQuasiIdeal I) hP,
      (s.le_idealClosure I).trans hP.le⟩, fun Q ⟨hQp, hQq, hIQ⟩ hQP ↦ ?_⟩
    exact hP.2 ⟨hQp, (s.idealClosure_mono hIQ).trans_eq (isQuasiIdeal_iff.mp hQq)⟩ hQP

/-- For finitary `s` and quasi-$\star$-ideal `I`, `s.semistarMinimalPrimes I = I.minimalPrimes`.
-/
theorem IsQuasiIdeal.semistarMinimalPrimes_eq_minimalPrimes {s : SemistarOperation R K}
    (hs : s.IsFinitary) {I : Ideal R} (hI : s.IsQuasiIdeal I) :
    s.semistarMinimalPrimes I = I.minimalPrimes := by
  rw [semistarMinimalPrimes_eq_minimalPrimes_idealClosure_of_isFinitary hs, isQuasiIdeal_iff.mp hI]

/-- An ideal `I : Ideal R` is a *$\star$-SFT-ideal* if there exist `J ≤ I` with `J.FG` and `k > 0`
such that `a ^ k ∈ s (Submodule.map f J)` for all `a ∈ s.finitary (Submodule.map f I)`. -/
def IsSemistarSFTIdeal (s : SemistarOperation R K) (I : Ideal R) : Prop :=
  ∃ J : Ideal R, J.FG ∧ J ≤ I ∧ ∃ k : ℕ, 0 < k ∧
    ∀ a ∈ s.finitary (Submodule.map (Algebra.linearMap R K) I),
      a ^ k ∈ s (Submodule.map (Algebra.linearMap R K) J)

theorem isSemistarSFTIdeal_def (s : SemistarOperation R K) (I : Ideal R) :
    s.IsSemistarSFTIdeal I ↔ ∃ J : Ideal R, J.FG ∧ J ≤ I ∧ ∃ k : ℕ, 0 < k ∧
      ∀ a ∈ s.finitary (Submodule.map (Algebra.linearMap R K) I),
        a ^ k ∈ s (Submodule.map (Algebra.linearMap R K) J) := Iff.rfl

theorem isSemistarSFTIdeal_iff {s : SemistarOperation R K} {I : Ideal R} :
    s.IsSemistarSFTIdeal I ↔ ∃ J : Ideal R, J.FG ∧ J ≤ I ∧ ∃ k : ℕ, 0 < k ∧
      ∀ a ∈ s.finitary (Submodule.map (Algebra.linearMap R K) I),
        a ^ k ∈ s (Submodule.map (Algebra.linearMap R K) J) := Iff.rfl

/-- The zero ideal `⊥` is always a $\star$-SFT-ideal. -/
theorem isSemistarSFTIdeal_bot (s : SemistarOperation R K) : s.IsSemistarSFTIdeal ⊥ :=
  ⟨⊥, Submodule.fg_bot, le_rfl, 1, Nat.one_pos, fun a ha ↦ by
    rw [Submodule.map_bot, map_bot] at ha ⊢
    rw [(Submodule.mem_bot R).mp ha, pow_one]; exact Submodule.zero_mem _⟩

/-- `R` is a *$\star$-SFT-ring* if every nonzero ideal is a $\star$-SFT-ideal. -/
def IsSemistarSFTRing (s : SemistarOperation R K) : Prop :=
  ∀ I : Ideal R, I ≠ ⊥ → s.IsSemistarSFTIdeal I

theorem isSemistarSFTRing_def (s : SemistarOperation R K) :
    s.IsSemistarSFTRing ↔ ∀ I : Ideal R, I ≠ ⊥ → s.IsSemistarSFTIdeal I := Iff.rfl

theorem isSemistarSFTRing_iff {s : SemistarOperation R K} :
    s.IsSemistarSFTRing ↔ ∀ I : Ideal R, I ≠ ⊥ → s.IsSemistarSFTIdeal I := Iff.rfl

/-- Because `⊥` is $\star$-SFT, `s.IsSemistarSFTRing` holds iff every ideal is $\star$-SFT. -/
theorem isSemistarSFTRing_iff_forall {s : SemistarOperation R K} :
    s.IsSemistarSFTRing ↔ ∀ I : Ideal R, s.IsSemistarSFTIdeal I :=
  ⟨fun h I ↦ if hI : I = ⊥ then hI ▸ s.isSemistarSFTIdeal_bot else h I hI, fun h I _ ↦ h I⟩

end QuasiIdealsAndMinimalPrimes

section ConcreteWitnesses

/-- The subalgebra $\mathbb{Z}[1/2] \subset \mathbb{Q}$ of dyadic rationals. -/
@[expose] def dyadicSubalgebra : Subalgebra ℤ ℚ where
  carrier := { q : ℚ | ∃ n : ℕ, ∃ k : ℤ, q * (2 : ℚ) ^ n = k }
  add_mem' := by
    rintro a b ⟨n₁, k₁, ha⟩ ⟨n₂, k₂, hb⟩
    refine ⟨n₁ + n₂, k₁ * (2 : ℤ) ^ n₂ + k₂ * (2 : ℤ) ^ n₁, ?_⟩; push_cast
    rw [show (a + b) * (2 : ℚ) ^ (n₁ + n₂) =
      (a * 2 ^ n₁) * 2 ^ n₂ + (b * 2 ^ n₂) * 2 ^ n₁ by ring, ha, hb]
  mul_mem' := by
    rintro a b ⟨n₁, k₁, ha⟩ ⟨n₂, k₂, hb⟩
    refine ⟨n₁ + n₂, k₁ * k₂, ?_⟩; push_cast
    rw [show a * b * (2 : ℚ) ^ (n₁ + n₂) = (a * 2 ^ n₁) * (b * 2 ^ n₂) by ring, ha, hb]
  algebraMap_mem' r := ⟨0, r, by simp⟩

@[grind =] theorem mem_dyadicSubalgebra_iff {q : ℚ} :
    q ∈ dyadicSubalgebra ↔ ∃ n : ℕ, ∃ k : ℤ, q * (2 : ℚ) ^ n = k := Iff.rfl

private lemma one_ne_bot_int_rat : (1 : Submodule ℤ ℚ) ≠ ⊥ := fun h0 ↦ by
  have h1 : (1 : ℚ) ∈ (⊥ : Submodule ℤ ℚ) := h0 ▸ Submodule.one_le.mp le_rfl; norm_num at h1

private lemma half_notMem_one_int_rat : (1 / 2 : ℚ) ∉ (1 : Submodule ℤ ℚ) := fun h ↦ by
  obtain ⟨m, hm⟩ := Submodule.mem_one.mp h
  have hz : (2 : ℤ) * m = 1 := by
    exact_mod_cast (by simpa [Int.cast_mul, mul_comm] using congrArg (· * (2 : ℚ)) hm :
      ((2 : ℤ) * m : ℚ) = 1)
  omega

/-- The rational number `1 / 2` belongs to `dyadicSubalgebra`. -/
theorem half_mem_dyadicSubalgebra : (1 / 2 : ℚ) ∈ dyadicSubalgebra := ⟨1, 1, by norm_num⟩

/-- The rational number `1 / 3` does not belong to `dyadicSubalgebra`. -/
theorem third_notMem_dyadicSubalgebra : (1 / 3 : ℚ) ∉ dyadicSubalgebra := by
  rintro ⟨n, k, hk⟩
  have hz : (2 : ℤ) ^ n = 3 * k := by exact_mod_cast (show (2 : ℚ) ^ n = 3 * k by linarith)
  have hnat : (2 : ℕ) ^ n = 3 * k.natAbs := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hz
  exact absurd (Nat.Prime.dvd_of_dvd_pow (by decide) ⟨k.natAbs, hnat⟩) (by decide)

/-- Strict separation of semistar operations over `ℤ` in `ℚ`: `⊥ < ⊤`. -/
theorem bot_lt_top_int_rat : (⊥ : SemistarOperation ℤ ℚ) < ⊤ :=
  bot_le.lt_of_ne fun h ↦ half_notMem_one_int_rat <| by
    have h1 := DFunLike.congr_fun h 1
    rw [bot_apply, top_apply_of_ne_bot one_ne_bot_int_rat] at h1; rw [h1]; exact Submodule.mem_top

/-- Concrete nontriviality witness for `SemistarOperation ℤ ℚ`. -/
instance instNontrivialSemistarOperationIntRat : Nontrivial (SemistarOperation ℤ ℚ) :=
  ⟨⟨⊥, ⊤, bot_lt_top_int_rat.ne⟩⟩

/-- Strict lower separation for the dyadic overring operation: `⊥ < ofSubalgebra dyadicSubalgebra`.
-/
theorem bot_lt_ofSubalgebra_dyadic :
    (⊥ : SemistarOperation ℤ ℚ) < ofSubalgebra dyadicSubalgebra :=
  bot_le.lt_of_ne fun h ↦ half_notMem_one_int_rat <| by
    have h1 := DFunLike.congr_fun h 1
    rw [bot_apply, ofSubalgebra_one] at h1; rw [h1]; exact half_mem_dyadicSubalgebra

/-- Strict upper separation for the dyadic overring operation: `ofSubalgebra dyadicSubalgebra < ⊤`.
-/
theorem ofSubalgebra_dyadic_lt_top :
    ofSubalgebra dyadicSubalgebra < (⊤ : SemistarOperation ℤ ℚ) :=
  le_top.lt_of_ne fun h ↦ third_notMem_dyadicSubalgebra <| by
    have h1 := DFunLike.congr_fun h 1
    rw [ofSubalgebra_one, top_apply_of_ne_bot one_ne_bot_int_rat] at h1
    change (1 / 3 : ℚ) ∈ Subalgebra.toSubmodule dyadicSubalgebra; rw [h1]; exact Submodule.mem_top

/-- The dyadic overring semistar operation is not a `(semi)star` operation. -/
theorem not_isSemistar_ofSubalgebra_dyadic : ¬ (ofSubalgebra dyadicSubalgebra).IsSemistar :=
  fun h ↦ half_notMem_one_int_rat <| by
    rw [isSemistar_iff, ofSubalgebra_one] at h; rw [← h]; exact half_mem_dyadicSubalgebra

/-- On `dyadicSubalgebra.toSubmodule`, `vSemistarOperation ℤ ℚ` evaluates to `⊤`. -/
theorem vSemistarOperation_dyadic_eq_top :
    vSemistarOperation ℤ ℚ (Subalgebra.toSubmodule dyadicSubalgebra) = ⊤ := by
  rw [vSemistarOperation_apply, vSemistarFun_def, Submodule.eq_top_iff']
  intro z; simp only [Submodule.mem_iInf]; intro c hc; exfalso
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [zero_smul, Submodule.zero_eq_bot, le_bot_iff] at hc
    have h1 : (1 : ℚ) ∈ (⊥ : Submodule ℤ ℚ) := hc ▸ dyadicSubalgebra.one_mem; norm_num at h1
  have hdvd : ∀ n : ℕ, (2 : ℕ) ^ n ∣ c.den := fun n ↦ by
    obtain ⟨m, hm⟩ := Submodule.mem_one.mp ((Submodule.mem_smul_iff_inv_mul_mem hc0).mp
      (hc (dyadicSubalgebra.pow_mem half_mem_dyadicSubalgebra n)))
    have hrat : (c : ℚ) * (m : ℤ) = (1 / 2 : ℚ) ^ n := by
      simpa only [← mul_assoc, mul_inv_cancel₀ hc0, one_mul, Algebra.algebraMap_eq_smul_one,
        zsmul_eq_mul, mul_one] using congrArg (c * ·) hm
    have hq_mul : (c.num : ℚ) * (m : ℚ) * (2 : ℚ) ^ n = (c.den : ℚ) := by
      have hq : (c.num : ℚ) / (c.den : ℚ) * (m : ℚ) = 1 / (2 : ℚ) ^ n := by
        simpa only [Rat.num_div_den, one_div, inv_pow] using hrat
      rw [div_mul_eq_mul_div,
        div_eq_div_iff (Nat.cast_ne_zero.mpr c.den_nz) (pow_ne_zero n (by norm_num)), one_mul] at hq
      exact hq
    have hz : c.num * m * (2 : ℤ) ^ n = c.den := by exact_mod_cast hq_mul
    have hna : c.num.natAbs * m.natAbs * 2 ^ n = c.den := by
      simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hz
    exact ⟨c.num.natAbs * m.natAbs, hna.symm.trans (mul_comm _ _)⟩
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero c.den_nz) (hdvd c.den))
    (not_le_of_gt Nat.lt_two_pow_self)

/-- On `dyadicSubalgebra.toSubmodule`, `tSemistarOperation ℤ ℚ` equals itself. -/
theorem tSemistarOperation_dyadic_eq_self :
    tSemistarOperation ℤ ℚ (Subalgebra.toSubmodule dyadicSubalgebra) =
      Subalgebra.toSubmodule dyadicSubalgebra := by
  classical
  refine le_antisymm ?_ ((tSemistarOperation ℤ ℚ).le_self _)
  intro x hx; rw [tSemistarOperation_def, mem_finitary_iff] at hx
  obtain ⟨F, hFD, ⟨T, hT⟩, hxF⟩ := hx
  choose exp num hexp using fun t : T ↦ hFD (hT ▸ Submodule.subset_span t.property)
  let N : ℕ := T.attach.sup exp
  have hpow0 : ((1 / 2 : ℚ) ^ N) ≠ 0 := pow_ne_zero N (by norm_num)
  have hFN : F ≤ ((1 / 2 : ℚ) ^ N) • (1 : Submodule ℤ ℚ) := by
    rw [← hT, Submodule.span_le]; intro t ht
    have hle : exp ⟨t, ht⟩ ≤ N := Finset.le_sup (Finset.mem_attach T ⟨t, ht⟩)
    refine (Submodule.mem_smul_iff_inv_mul_mem hpow0).mpr (Submodule.mem_one.mpr
      ⟨num ⟨t, ht⟩ * (2 : ℤ) ^ (N - exp ⟨t, ht⟩), ?_⟩)
    have hmul : t * (2 : ℚ) ^ N = ((num ⟨t, ht⟩ * (2 : ℤ) ^ (N - exp ⟨t, ht⟩) : ℤ) : ℚ) := by
      push_cast; rw [← hexp ⟨t, ht⟩, mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
    rw [eq_intCast, ← hmul, one_div, inv_pow, inv_inv, mul_comm]
  have hxv : x ∈ ((1 / 2 : ℚ) ^ N) • (1 : Submodule ℤ ℚ) := by
    rw [vSemistarOperation_apply, vSemistarFun_def] at hxF
    exact ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hxF ((1 / 2 : ℚ) ^ N))) hFN
  obtain ⟨m, hm⟩ := Submodule.mem_one.mp ((Submodule.mem_smul_iff_inv_mul_mem hpow0).mp hxv)
  exact ⟨N, m, by rw [eq_intCast] at hm; rw [hm, one_div, inv_pow, inv_inv, mul_comm]⟩

/-- Over the Noetherian domain `ℤ`, `vSemistarOperation ℤ ℚ` is not finitary. -/
theorem not_isFinitary_vSemistarOperation_int : ¬ (vSemistarOperation ℤ ℚ).IsFinitary := by
  intro h; rw [isFinitary_iff, ← tSemistarOperation_def] at h
  have heq := congrArg (· (Subalgebra.toSubmodule dyadicSubalgebra)) h
  rw [tSemistarOperation_dyadic_eq_self, vSemistarOperation_dyadic_eq_top] at heq
  exact third_notMem_dyadicSubalgebra (show (1 / 3 : ℚ) ∈ Subalgebra.toSubmodule dyadicSubalgebra
    from heq.symm ▸ Submodule.mem_top)

/-- Over `ℤ` in `ℚ`, `tSemistarOperation ℤ ℚ < vSemistarOperation ℤ ℚ`. -/
theorem tSemistarOperation_lt_vSemistarOperation_int :
    tSemistarOperation ℤ ℚ < vSemistarOperation ℤ ℚ :=
  ((vSemistarOperation ℤ ℚ).finitary_le).lt_of_ne fun h ↦
    not_isFinitary_vSemistarOperation_int (isFinitary_iff.mpr h)

/-- Over `ℤ` in `ℚ`, `vSemistarOperation ℤ ℚ < ⊤`. -/
theorem vSemistarOperation_lt_top_int :
    vSemistarOperation ℤ ℚ < (⊤ : SemistarOperation ℤ ℚ) :=
  le_top.lt_of_ne fun h ↦ half_notMem_one_int_rat <| by
    have h1 := DFunLike.congr_fun h 1
    rw [vSemistarOperation_one_eq_one, top_apply_of_ne_bot one_ne_bot_int_rat] at h1
    rw [h1]; exact Submodule.mem_top

end ConcreteWitnesses

end SemistarOperation

end PaperLib.RingTheory
