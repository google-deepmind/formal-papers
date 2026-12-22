module

public import Mathlib.RingTheory.Perfection
public import TauCeti.RingTheory.Perfect.Colimit

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.LocalProperties.Basic
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfection

/-!
# Categorical Permanence, Zariski Locality, and Inverse-Limit Perfection

This module establishes the categorical permanence, Zariski local-to-global principles,
inverse-limit perfection and perfect-core structure, $F$-surjective colimit collapse, and concrete
nontrivial positive and negative witnesses for `PerfectRing`:

1. **Categorical permanence**: `PerfectRing M p` holds
   unconditionally on subsingleton carriers (`Subsingleton.instPerfectRing`), characterizes
   subsingletons at exponent `0` (`perfectRing_zero_iff`), holds at exponent `1` and is closed under
   products and powers of exponents on arbitrary (not necessarily commutative) monoids
   (`PerfectRing.of_one`, `PerfectRing.of_mul`, `PerfectRing.of_pow`), transfers across
   multiplicative and ring equivalences (`MulEquiv.perfectRing_iff`, `RingEquiv.perfectRing`,
   `RingEquiv.perfectRing_iff`), passes to and from arbitrary indexed
   products (`Pi.instPerfectRing`, `Pi.perfectRing_iff`), is preserved under filtered colimits of
   commutative monoids (`DirectLimit.instPerfectRing`), and localizes to arbitrary commutative
   semiring localizations without characteristic or primality assumptions
   (`IsLocalization.perfectRing`, `Localization.instPerfectRing`).
2. **Zariski local-to-global principle**: for any commutative ring
   `R` and arbitrary exponent `p : ℕ` (with no exponential characteristic or primality assumption),
   `PerfectRing R p` descends along any Zariski-open cover whose elements span the unit ideal
   (`PerfectRing.of_localizationSpan`, `perfectRing_iff_forall_localizationAway_of_span_eq_top`) and
   is equivalent to perfection at all prime ideals and at all maximal ideals
   (`perfectRing_tfae_atPrime`, `perfectRing_iff_forall_isPrime`,
   `perfectRing_iff_forall_isMaximal`).
3. **Inverse-limit perfection, perfect core, and $F$-surjective colimit collapse**:
   coordinate maps of `Perfection` are bijective if and
   only if the base carrier is perfect (`Perfection.bijective_coeffMonoidHom_iff`,
   `Perfection.mulEquivOfPerfectRing`, `Perfection.coeffMulEquivOfPerfectRing`,
   `Perfection.bijective_coeff_iff`, `Perfection.ringEquivOfPerfectRing`,
   `Perfection.coeffRingEquivOfPerfectRing`). Over a commutative ring of exponential characteristic
   `p`, the intersection of iterated Frobenius images defines the perfect core subring
   (`perfectCoreSubring`), which contains every perfect subring
   (`Subring.le_perfectCoreSubring_of_perfectRing`) and equals `⊤` precisely when Frobenius is
   surjective (`perfectCoreSubring_eq_top_iff`). When `R` is reduced of prime characteristic `p`,
   `Perfection R p` embeds via `coeff R p 0` isomorphically onto `perfectCoreSubring R p`
   (`Perfection.coeff_injective`, `Perfection.range_coeff_zero_eq_perfectCoreSubring`,
   `Perfection.ringEquivPerfectCoreSubring`, `PerfectRing.instPerfectRingPerfectCoreSubring`).
   Dually, when `(p : R) = 0` for prime `p`, `TauCeti.ColimitPerfection.of` is bijective iff `R` is
   perfect (`PaperLib.ColimitPerfection.bijective_of_iff`), its kernel is `nilradical R`
   (`PaperLib.ColimitPerfection.ker_of_eq_nilradical`), and surjectivity of `x ↦ x ^ p` collapses
   the colimit perfection to `R ⧸ nilradical R`
   (`PaperLib.ColimitPerfection.surjective_of_of_surjective_pow`,
   `PaperLib.ColimitPerfection.ringEquivQuotientNilradical`,
   `PaperLib.ColimitPerfection.perfectRing_quotient_nilradical_of_surjective_pow`,
   `PerfectClosure.ringEquivQuotientNilradical`).
4. **Nontrivial witnesses**: infinite product perfection on
   `ℕ → ZMod 2` (`perfectRing_nat_pi_zmod_two`), reduced imperfection on `Polynomial (ZMod 2)` with
   constant perfect core (`not_perfectRing_polynomial_zmod_two`,
   `perfectCoreSubring_polynomial_zmod_two`, `perfectCoreSubring_polynomial_zmod_two_ne_top`), and a
   nontrivial non-reduced ring with surjective Frobenius that is not perfect
   (`exists_surjective_frobenius_not_perfectRing`).

## Main declarations

- `Subsingleton.instPerfectRing`, `perfectRing_zero_iff`, `PerfectRing.of_one`,
  `PerfectRing.of_mul`, `PerfectRing.of_pow`
- `MulEquiv.perfectRing_iff`, `RingEquiv.perfectRing`, `RingEquiv.perfectRing_iff`
- `Pi.instPerfectRing`, `Pi.perfectRing_iff`
- `DirectLimit.instPerfectRing`
- `IsLocalization.perfectRing`, `Localization.instPerfectRing`
- `PerfectRing.of_localizationSpan`, `perfectRing_iff_forall_localizationAway_of_span_eq_top`,
  `perfectRing_tfae_atPrime`, `perfectRing_iff_forall_isPrime`, `perfectRing_iff_forall_isMaximal`
- `Perfection.bijective_coeffMonoidHom_iff`, `Perfection.mulEquivOfPerfectRing`,
  `Perfection.mulEquivOfPerfectRing_def`, `Perfection.mulEquivOfPerfectRing_apply`,
  `Perfection.mulEquivOfPerfectRing_symm_coeffMonoidHom`, `Perfection.coeffMulEquivOfPerfectRing`,
  `Perfection.coeffMulEquivOfPerfectRing_def`, `Perfection.coeffMulEquivOfPerfectRing_apply`,
  `Perfection.coeffMonoidHom_coeffMulEquivOfPerfectRing_symm_self`
- `Perfection.bijective_coeff_iff`, `Perfection.ringEquivOfPerfectRing`,
  `Perfection.ringEquivOfPerfectRing_def`, `Perfection.ringEquivOfPerfectRing_apply`,
  `Perfection.coeff_ringEquivOfPerfectRing_symm`, `Perfection.coeffRingEquivOfPerfectRing`,
  `Perfection.coeffRingEquivOfPerfectRing_def`, `Perfection.coeffRingEquivOfPerfectRing_apply`,
  `Perfection.coeff_coeffRingEquivOfPerfectRing_symm_self`
- `perfectCoreSubring`, `perfectCoreSubring_def`, `mem_perfectCoreSubring`,
  `perfectCoreSubring_eq_top_iff`, `Subring.le_perfectCoreSubring_of_perfectRing`
- `Perfection.coeff_injective`, `Perfection.range_coeff_zero_eq_perfectCoreSubring`,
  `Perfection.ringEquivPerfectCoreSubring`, `Perfection.ringEquivPerfectCoreSubring_def`,
  `Perfection.coe_ringEquivPerfectCoreSubring_apply`,
  `PerfectRing.instPerfectRingPerfectCoreSubring`
- `PaperLib.ColimitPerfection.bijective_of_iff`,
  `PaperLib.ColimitPerfection.ker_of_eq_nilradical`,
  `PaperLib.ColimitPerfection.surjective_of_of_surjective_pow`,
  `PaperLib.ColimitPerfection.ringEquivQuotientNilradical`,
  `PaperLib.ColimitPerfection.ringEquivQuotientNilradical_def`,
  `PaperLib.ColimitPerfection.ringEquivQuotientNilradical_mk`,
  `PaperLib.ColimitPerfection.perfectRing_quotient_nilradical_of_surjective_pow`,
  `PerfectClosure.ringEquivQuotientNilradical`, `PerfectClosure.ringEquivQuotientNilradical_def`,
  `PerfectClosure.ringEquivQuotientNilradical_mk`
- `perfectRing_nat_pi_zmod_two`, `not_perfectRing_polynomial_zmod_two`,
  `perfectCoreSubring_polynomial_zmod_two`, `perfectCoreSubring_polynomial_zmod_two_ne_top`,
  `exists_surjective_frobenius_not_perfectRing`

## References

* Bhargav Bhatt and Peter Scholze, *Projectivity of the Witt vector affine Grassmannian*,
  Inventiones mathematicae (2016), `doi:10.1007/s00222-016-0710-4`.
* Bhargav Bhatt and Peter Scholze, *The pro-étale topology for schemes*, Astérisque,
  Société Mathématique de France, 2015, pp. 99–201, `ISBN 978-2-85629-805-3`.
* Hideyuki Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987,
  `doi:10.1017/cbo9781139171762`.
-/

public section

namespace PaperLib

/-! ### Categorical permanence of `PerfectRing` -/

section Subsingleton

namespace Subsingleton

/-- Every subsingleton carrier equipped with natural-number powers is perfect for every exponent
`p : ℕ`. -/
scoped instance instPerfectRing {M : Type*} [Pow M ℕ] [Subsingleton M] (p : ℕ) :
    PerfectRing M p where
  bijective_frobenius := ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun x ↦ ⟨x, Subsingleton.elim _ _⟩⟩

end Subsingleton

/-- On a monoid `M`, perfection at exponent `0` holds if and only if `M` is a subsingleton. -/
@[scoped grind =]
theorem perfectRing_zero_iff {M : Type*} [Monoid M] : PerfectRing M 0 ↔ Subsingleton M :=
  ⟨fun h ↦ ⟨fun _ _ ↦ h.bijective_frobenius.1 (by simp)⟩,
    fun _ ↦ Subsingleton.instPerfectRing 0⟩

/-- Every monoid `M` (not necessarily commutative) satisfies `PerfectRing M 1`. -/
theorem PerfectRing.of_one (M : Type*) [Monoid M] : PerfectRing M 1 :=
  ⟨by simp_rw [pow_one]; exact Function.bijective_id⟩

/-- If a monoid `M` (not necessarily commutative) satisfies both `PerfectRing M p` and
`PerfectRing M q`, then `M` satisfies `PerfectRing M (p * q)`. -/
theorem PerfectRing.of_mul (M : Type*) [Monoid M] (p q : ℕ) [PerfectRing M p] [PerfectRing M q] :
    PerfectRing M (p * q) :=
  ⟨by
    simp_rw [pow_mul]
    exact (PerfectRing.bijective_frobenius (R := M) (p := q)).comp
      (PerfectRing.bijective_frobenius (R := M) (p := p))⟩

/-- If a monoid `M` (not necessarily commutative) satisfies `PerfectRing M p`, then `M` satisfies
`PerfectRing M (p ^ n)` for every `n : ℕ`. -/
theorem PerfectRing.of_pow (M : Type*) [Monoid M] (p n : ℕ) [PerfectRing M p] :
    PerfectRing M (p ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using PerfectRing.of_one M
  | succ n ih => rw [pow_succ]; have := ih; exact PerfectRing.of_mul M (p ^ n) p

end Subsingleton

section Equiv

/-- A multiplicative equivalence `e : M ≃* N` of monoids preserves and reflects `PerfectRing · p`
for any `p : ℕ`. -/
theorem MulEquiv.perfectRing_iff {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N) (p : ℕ) :
    PerfectRing M p ↔ PerfectRing N p :=
  ⟨fun _ ↦ _root_.MulEquiv.perfectRing e p, fun _ ↦ _root_.MulEquiv.perfectRing e.symm p⟩

/-- Transport `PerfectRing R p` across a ring equivalence `e : R ≃+* S` of semirings. -/
theorem RingEquiv.perfectRing {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S) (p : ℕ)
    [PerfectRing R p] : PerfectRing S p :=
  _root_.MulEquiv.perfectRing e.toMulEquiv p

/-- A ring equivalence `e : R ≃+* S` of semirings preserves and reflects `PerfectRing · p` for any
`p : ℕ`. -/
theorem RingEquiv.perfectRing_iff {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S) (p : ℕ) :
    PerfectRing R p ↔ PerfectRing S p :=
  MulEquiv.perfectRing_iff e.toMulEquiv p

end Equiv

section Pi

namespace Pi

/-- An arbitrary indexed product `∀ i, M i` of carriers satisfying `PerfectRing (M i) p` satisfies
`PerfectRing (∀ i, M i) p`. -/
scoped instance instPerfectRing {ι : Type*} {M : ι → Type*} [∀ i, Pow (M i) ℕ] (p : ℕ)
    [∀ i, PerfectRing (M i) p] : PerfectRing (∀ i, M i) p where
  bijective_frobenius := by
    refine ⟨fun f g hfg ↦ funext fun i ↦ ?_, fun g ↦ ?_⟩
    · exact (PerfectRing.bijective_frobenius (R := M i) (p := p)).1 (congrFun hfg i)
    · choose f hf using fun i ↦ (PerfectRing.bijective_frobenius (R := M i) (p := p)).2 (g i)
      exact ⟨f, funext hf⟩

/-- An indexed product `∀ i, M i` of monoids satisfies `PerfectRing (∀ i, M i) p` if and only if
every factor `M i` satisfies `PerfectRing (M i) p`. -/
theorem perfectRing_iff {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)] (p : ℕ) :
    PerfectRing (∀ i, M i) p ↔ ∀ i, PerfectRing (M i) p := by
  refine ⟨fun h i ↦ ⟨⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩⟩, fun _ ↦ inferInstance⟩
  · classical
    have hupd : (Function.update (1 : ∀ j, M j) i x) ^ p =
        (Function.update (1 : ∀ j, M j) i y) ^ p := by
      ext j; by_cases hij : j = i
      · subst hij; simpa using hxy
      · simp [hij]
    simpa using congrFun (h.bijective_frobenius.1 hupd) i
  · classical
    obtain ⟨f, hf⟩ := h.bijective_frobenius.2 (Function.update (1 : ∀ j, M j) i y)
    exact ⟨f i, by simpa using congrFun hf i⟩

end Pi

end Pi

section DirectLimit

namespace DirectLimit

/-- The filtered colimit `DirectLimit G f` over a nonempty directed preorder of commutative monoids
`G i` satisfying `PerfectRing (G i) p` satisfies `PerfectRing (DirectLimit G f) p`. -/
scoped instance instPerfectRing {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {G : ι → Type*} [∀ i, CommMonoid (G i)] {T : ∀ ⦃i j : ι⦄, i ≤ j → Type*}
    (f : ∀ i j (h : i ≤ j), T h) [∀ i j (h : i ≤ j), FunLike (T h) (G i) (G j)]
    [∀ i j h, MonoidHomClass (T h) (G i) (G j)] [DirectedSystem G (f · · ·)] (p : ℕ)
    [∀ i, PerfectRing (G i) p] : PerfectRing (DirectLimit G f) p where
  bijective_frobenius := by
    refine ⟨fun z w hzw ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨i, x, y, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ f z w
      dsimp only at hzw; rw [DirectLimit.npow_def, DirectLimit.npow_def] at hzw
      obtain ⟨k, hix, hiy, hk⟩ := Quotient.eq.mp hzw
      rw [map_pow, map_pow] at hk
      exact Quotient.sound ⟨k, hix, hiy,
        (PerfectRing.bijective_frobenius (R := G k) (p := p)).1 hk⟩
    · obtain ⟨i, x, rfl⟩ := DirectLimit.exists_eq_mk f z
      obtain ⟨y, hy⟩ := (PerfectRing.bijective_frobenius (R := G i) (p := p)).2 x
      exact ⟨⟦⟨i, y⟩⟧, by dsimp only at hy ⊢; rw [DirectLimit.npow_def, hy]⟩

end DirectLimit

end DirectLimit

section Localization

/-- Any localization `S` of a commutative semiring `R` at a submonoid `M` inherits `PerfectRing S p`
from `PerfectRing R p` for any `p : ℕ` (with no characteristic or primality assumption). -/
theorem IsLocalization.perfectRing {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] (p : ℕ) [PerfectRing R p] : PerfectRing S p := by
  rcases p with _ | k
  · rw [perfectRing_zero_iff]
    have : Subsingleton R := (perfectRing_zero_iff (M := R)).mp inferInstance
    exact IsLocalization.subsingleton (Subsingleton.elim (0 : R) 1 ▸ M.one_mem)
  · have hR := PerfectRing.bijective_frobenius (R := R) (p := k + 1)
    refine ⟨⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩⟩
    · dsimp only at hxy
      obtain ⟨a, b, s, hx, hy⟩ := IsLocalization.surj₂ M S x y
      have hpow : algebraMap R S (a ^ (k + 1)) = algebraMap R S (b ^ (k + 1)) := by
        rw [map_pow, map_pow, ← hx, ← hy, mul_pow, mul_pow, hxy]
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M S).mp hpow
      obtain ⟨d, hd⟩ := hR.2 (c : R); dsimp only at hd
      have hda : d * a = d * b := hR.1 (by dsimp only; rw [mul_pow, mul_pow, hd, hc])
      have hca : (c : R) * a = (c : R) * b := by
        calc
          (c : R) * a = d ^ k * (d * a) := by rw [← hd, pow_succ, mul_assoc]
          _ = d ^ k * (d * b) := by rw [hda]
          _ = (c : R) * b := by rw [← mul_assoc, ← pow_succ, hd]
      have hab : algebraMap R S a = algebraMap R S b :=
        (IsLocalization.eq_iff_exists M S).mpr ⟨c, hca⟩
      exact (IsLocalization.map_units S s).mul_left_inj.mp (hx.trans (hab.trans hy.symm))
    · dsimp only
      obtain ⟨⟨r, m⟩, hz⟩ := IsLocalization.surj M z
      obtain ⟨u, hu⟩ := hR.2 (r * (m : R) ^ k); dsimp only at hu
      refine ⟨IsLocalization.mk' S u m, ?_⟩
      apply ((IsLocalization.map_units S m).pow (k + 1)).mul_left_inj.mp
      rw [← mul_pow, IsLocalization.mk'_spec, ← map_pow, hu, map_mul, map_pow, ← hz]; ring

namespace Localization

/-- The canonical localization `Localization M` of a commutative semiring `R` inherits
`PerfectRing (Localization M) p` from `PerfectRing R p` for any `p : ℕ`. -/
scoped instance instPerfectRing {R : Type*} [CommSemiring R] (M : Submonoid R) (p : ℕ)
    [PerfectRing R p] : PerfectRing (Localization M) p :=
  IsLocalization.perfectRing M p

end Localization

end Localization

/-! ### Zariski local-to-global principle for `PerfectRing` -/

section ZariskiLocality

variable {R : Type*} [CommRing R]

private lemma surj_pow_of_span_pow_root {k : ℕ} {r : R}
    (hinj : Function.Injective fun x : R ↦ x ^ (k + 1)) {s : Set R} (hs : Ideal.span s = ⊤)
    (hroot : ∀ f ∈ s, ∃ (n : ℕ) (b : R), b ^ (k + 1) = r * f ^ ((k + 1) * n)) :
    ∃ x : R, x ^ (k + 1) = r := by
  classical
  obtain ⟨t, hts, ht⟩ := (Ideal.span_eq_top_iff_finite s).mp hs
  choose n b hb using fun f : t ↦ hroot f.val (hts f.property)
  let N : ℕ := t.attach.sup n
  let B : t → R := fun f ↦ b f * f.val ^ (N - n f)
  have hB (f : t) : B f ^ (k + 1) = r * f.val ^ ((k + 1) * N) := by
    have hexp : (k + 1) * n f + (N - n f) * (k + 1) = (k + 1) * N := by
      have hle : n f ≤ N := Finset.le_sup (t.mem_attach f)
      calc
        (k + 1) * n f + (N - n f) * (k + 1) = (k + 1) * (n f + (N - n f)) := by ring
        _ = (k + 1) * N := by rw [Nat.add_sub_cancel' hle]
    calc
      B f ^ (k + 1) = b f ^ (k + 1) * (f.val ^ (N - n f)) ^ (k + 1) := mul_pow _ _ _
      _ = r * f.val ^ ((k + 1) * n f + (N - n f) * (k + 1)) := by
        rw [hb f, mul_assoc, ← pow_mul, ← pow_add]
      _ = r * f.val ^ ((k + 1) * N) := by rw [hexp]
  have hcompat (f g : t) : B f * g.val ^ N = B g * f.val ^ N := hinj <| by
    have hBf : (B f * g.val ^ N) ^ (k + 1) = r * f.val ^ ((k + 1) * N) * g.val ^ (N * (k + 1)) := by
      rw [mul_pow, hB f, ← pow_mul]
    have hBg : (B g * f.val ^ N) ^ (k + 1) = r * g.val ^ ((k + 1) * N) * f.val ^ (N * (k + 1)) := by
      rw [mul_pow, hB g, ← pow_mul]
    change (B f * g.val ^ N) ^ (k + 1) = (B g * f.val ^ N) ^ (k + 1)
    rw [hBf, hBg, mul_comm (k + 1) N]; ring
  have hspanN : Ideal.span (Set.range fun f : t ↦ f.val ^ N) = ⊤ := by
    have := Ideal.span_pow_eq_top (t : Set R) ht N
    rwa [Set.image_eq_range] at this
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
    ((Ideal.eq_top_iff_one _).mp hspanN)
  let x : R := ∑ f : t, c f * B f
  have hxB (g : t) : x * g.val ^ N = B g := by
    calc
      x * g.val ^ N = ∑ f : t, c f * (B f * g.val ^ N) := by simp_rw [x, Finset.sum_mul, mul_assoc]
      _ = ∑ f : t, c f * (B g * f.val ^ N) := by simp_rw [hcompat _ g]
      _ = (∑ f : t, c f • f.val ^ N) * B g := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [smul_eq_mul]; ring
      _ = B g := by rw [hc, one_mul]
  have hxpow (g : t) : (x ^ (k + 1) - r) * g.val ^ ((k + 1) * N) = 0 := by
    calc
      (x ^ (k + 1) - r) * g.val ^ ((k + 1) * N)
        = (x * g.val ^ N) ^ (k + 1) - r * g.val ^ ((k + 1) * N) := by
          rw [sub_mul, mul_pow, ← pow_mul, mul_comm N (k + 1)]
      _ = B g ^ (k + 1) - r * g.val ^ ((k + 1) * N) := by rw [hxB g]
      _ = 0 := by rw [hB g, sub_self]
  have hspanKN : Ideal.span (Set.range fun g : t ↦ g.val ^ ((k + 1) * N)) = ⊤ := by
    have := Ideal.span_pow_eq_top (t : Set R) ht ((k + 1) * N)
    rwa [Set.image_eq_range] at this
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
    ((Ideal.eq_top_iff_one _).mp hspanKN)
  refine ⟨x, sub_eq_zero.mp ?_⟩
  calc
    x ^ (k + 1) - r = (x ^ (k + 1) - r) * ∑ g : t, d g • g.val ^ ((k + 1) * N) := by
      rw [hd, mul_one]
    _ = ∑ g : t, d g * ((x ^ (k + 1) - r) * g.val ^ ((k + 1) * N)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [smul_eq_mul]; ring
    _ = 0 := by simp [hxpow]

/-- **Zariski descent for `PerfectRing`**: if `s : Set R` spans the unit ideal of a commutative
ring `R` and every principal localization `Localization.Away (f : R)` (`f ∈ s`) satisfies
`PerfectRing · p`, then `R` satisfies `PerfectRing R p` (with no characteristic or primality
hypothesis on `p`). -/
theorem PerfectRing.of_localizationSpan {s : Set R} (hs : Ideal.span s = ⊤) (p : ℕ)
    (h : ∀ f : s, PerfectRing (Localization.Away (f : R)) p) : PerfectRing R p := by
  have hinj : Function.Injective fun x : R ↦ x ^ p := fun a b hab ↦ by
    refine Localization.algebraMap_injective_of_span_eq_top s hs (funext fun f ↦ ?_)
    exact (h f).bijective_frobenius.1 (by
      dsimp only at hab ⊢
      rw [Pi.algebraMap_apply, Pi.algebraMap_apply, ← map_pow, ← map_pow, hab])
  rcases p with _ | k
  · exact ⟨hinj, fun x ↦ ⟨x, hinj (by simp)⟩⟩
  · refine ⟨hinj, fun r ↦ surj_pow_of_span_pow_root hinj hs fun f hf ↦ ?_⟩
    obtain ⟨y, hy⟩ := (h ⟨f, hf⟩).bijective_frobenius.2 (algebraMap R (Localization.Away f) r)
    dsimp only at hy
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj f y
    have hpow : algebraMap R (Localization.Away f) (a ^ (k + 1)) =
        algebraMap R (Localization.Away f) (r * f ^ ((k + 1) * m)) := by
      rw [map_pow, ← ha, mul_pow, hy, map_mul, ← pow_mul, mul_comm m (k + 1), map_pow]
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq f hpow
    refine ⟨n + m, f ^ n * a, ?_⟩
    calc
      (f ^ n * a) ^ (k + 1) = f ^ (k * n) * (f ^ n * a ^ (k + 1)) := by
        rw [mul_pow, ← pow_mul, mul_comm n (k + 1), add_mul, one_mul, pow_add]; ring
      _ = f ^ (k * n) * (f ^ n * (r * f ^ ((k + 1) * m))) := by rw [hn]
      _ = r * f ^ ((k + 1) * (n + m)) := by
        have hexp : k * n + n + (k + 1) * m = (k + 1) * (n + m) := by ring
        rw [← hexp, pow_add, pow_add]; ring

/-- For a subset `s : Set R` spanning `⊤` in a commutative ring `R`, `PerfectRing R p` holds if and
only if `PerfectRing (Localization.Away (f : R)) p` holds for every `f : s`. -/
theorem perfectRing_iff_forall_localizationAway_of_span_eq_top {s : Set R}
    (hs : Ideal.span s = ⊤) (p : ℕ) :
    PerfectRing R p ↔ ∀ f : s, PerfectRing (Localization.Away (f : R)) p :=
  ⟨fun _ f ↦ IsLocalization.perfectRing (Submonoid.powers (f : R)) p,
    PerfectRing.of_localizationSpan hs p⟩

variable (R)

/-- **Zariski local-to-global equivalence (`List.TFAE`) for `PerfectRing`**: for any commutative
ring `R` and arbitrary exponent `p : ℕ`, the following are equivalent:
1. `PerfectRing R p`;
2. `PerfectRing (Localization.AtPrime P) p` for every prime ideal `P` of `R`;
3. `PerfectRing (Localization.AtPrime M) p` for every maximal ideal `M` of `R`. -/
theorem perfectRing_tfae_atPrime (p : ℕ) :
    List.TFAE [PerfectRing R p,
      ∀ (P : Ideal R) [P.IsPrime], PerfectRing (Localization.AtPrime P) p,
      ∀ (M : Ideal R) [M.IsMaximal], PerfectRing (Localization.AtPrime M) p] := by
  tfae_have 1 → 2
  | _, P, _ => IsLocalization.perfectRing P.primeCompl p
  tfae_have 2 → 3
  | h, M, _ => h M
  tfae_have 3 → 1
  | h => by
    have hinj : Function.Injective fun x : R ↦ x ^ p := fun a b hab ↦ by
      rw [← sub_eq_zero]
      refine eq_zero_of_localization (a - b) fun M hM ↦ ?_
      rw [map_sub, sub_eq_zero]
      exact (@h M hM).bijective_frobenius.1
        (by dsimp only at hab ⊢; rw [← map_pow, ← map_pow, hab])
    rcases p with _ | k
    · exact ⟨hinj, fun x ↦ ⟨x, hinj (by simp)⟩⟩
    · refine ⟨hinj, fun r ↦ ?_⟩
      let s : Set R := {f : R | ∃ b : R, b ^ (k + 1) = r * f ^ (k + 1)}
      have hs : Ideal.span s = ⊤ := by
        by_contra hne
        obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span s) hne
        have := hM.isPrime
        obtain ⟨y, hy⟩ := (@h M hM).bijective_frobenius.2 (algebraMap R (Localization.AtPrime M) r)
        dsimp only at hy
        obtain ⟨⟨a, m⟩, ha⟩ := IsLocalization.surj M.primeCompl y
        have hpow : algebraMap R (Localization.AtPrime M) (a ^ (k + 1)) =
            algebraMap R (Localization.AtPrime M) (r * (m : R) ^ (k + 1)) := by
          rw [map_pow, ← ha, mul_pow, hy, map_mul, map_pow]
        obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M.primeCompl _).mp hpow
        have hmem : (c : R) * (m : R) ∈ s := ⟨(c : R) * a, by
          calc
            ((c : R) * a) ^ (k + 1) = (c : R) ^ k * ((c : R) * a ^ (k + 1)) := by
              rw [mul_pow, pow_succ, mul_assoc]
            _ = (c : R) ^ k * ((c : R) * (r * (m : R) ^ (k + 1))) := by rw [hc]
            _ = r * ((c : R) * (m : R)) ^ (k + 1) := by rw [mul_pow, pow_succ (c : R) k]; ring⟩
        exact (c * m).property (hle (Ideal.subset_span hmem))
      exact surj_pow_of_span_pow_root hinj hs fun f ⟨b, hb⟩ ↦ ⟨1, b, by simpa using hb⟩
  tfae_finish

/-- A commutative ring `R` satisfies `PerfectRing R p` if and only if its localization
`Localization.AtPrime P` satisfies `PerfectRing · p` at every prime ideal `P` of `R`. -/
theorem perfectRing_iff_forall_isPrime (p : ℕ) :
    PerfectRing R p ↔ ∀ (P : Ideal R) [P.IsPrime], PerfectRing (Localization.AtPrime P) p :=
  (perfectRing_tfae_atPrime R p).out 1 2 rfl rfl

/-- A commutative ring `R` satisfies `PerfectRing R p` if and only if its localization
`Localization.AtPrime M` satisfies `PerfectRing · p` at every maximal ideal `M` of `R`. -/
theorem perfectRing_iff_forall_isMaximal (p : ℕ) :
    PerfectRing R p ↔ ∀ (M : Ideal R) [M.IsMaximal], PerfectRing (Localization.AtPrime M) p :=
  (perfectRing_tfae_atPrime R p).out 1 3 rfl rfl

end ZariskiLocality

/-! ### Inverse-limit perfection and perfect core -/

namespace Perfection

open _root_.Perfection

section CommMonoid

/-- For a commutative monoid `M` and `p n : ℕ`, the `n`-th coordinate homomorphism
`Perfection.coeffMonoidHom M p n` is bijective if and only if `M` satisfies `PerfectRing M p`. -/
theorem bijective_coeffMonoidHom_iff {M : Type*} [CommMonoid M] (p n : ℕ) :
    Function.Bijective (Perfection.coeffMonoidHom M p n) ↔ PerfectRing M p := by
  refine ⟨fun h ↦ ⟨?_⟩, fun _ ↦ ?_⟩
  · have hbij_succ : Function.Bijective (Perfection.coeffMonoidHom M p (n + 1)) := by
      have hid : ⇑(Perfection.coeffMonoidHom M p (n + 1)) =
          Perfection.coeffMonoidHom M p n ∘ (powMulEquiv (Perfection M p) p).symm := by
        ext f; exact (Perfection.coeffMonoidHom_symm_powMulEquiv f n).symm
      exact hid ▸ h.comp (powMulEquiv (Perfection M p) p).symm.bijective
    refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨f, rfl⟩ := hbij_succ.2 x
      obtain ⟨g, rfl⟩ := hbij_succ.2 y
      dsimp only at hxy
      rw [Perfection.coeffMonoidHom_pow_p', Perfection.coeffMonoidHom_pow_p'] at hxy; rw [h.1 hxy]
    · obtain ⟨f, rfl⟩ := h.2 x
      exact ⟨Perfection.coeffMonoidHom M p (n + 1) f, Perfection.coeffMonoidHom_pow_p' f n⟩
  · refine ⟨fun f g hfg ↦ Perfection.extMonoid fun m ↦ ?_,
      Perfection.coeffMonoidHom_surjective (PerfectRing.bijective_frobenius (R := M) (p := p)).2 n⟩
    have h0 : Perfection.coeffMonoidHom M p 0 f = Perfection.coeffMonoidHom M p 0 g := by
      rw [← Perfection.coeffMonoidHom_pow_p_pow_self f n,
        ← Perfection.coeffMonoidHom_pow_p_pow_self g n, hfg]
    refine (powMulEquiv M (p ^ m)).injective ?_
    change Perfection.coeffMonoidHom M p m f ^ p ^ m = Perfection.coeffMonoidHom M p m g ^ p ^ m
    rw [Perfection.coeffMonoidHom_pow_p_pow_self, Perfection.coeffMonoidHom_pow_p_pow_self, h0]

variable (M : Type*) [CommMonoid M] (p : ℕ) [PerfectRing M p]

/-- For a commutative monoid `M` satisfying `PerfectRing M p`, the zeroth coordinate map and
`Perfection.liftMonoidHom p M M (.id M)` form a canonical multiplicative equivalence
`Perfection M p ≃* M`. -/
@[expose] noncomputable def mulEquivOfPerfectRing : Perfection M p ≃* M where
  toFun := coeffMonoidHom M p 0
  invFun := liftMonoidHom p M M (.id M)
  left_inv f := extMonoid fun m ↦ by
    refine (powMulEquiv M (p ^ m)).injective ?_
    change coeffMonoidHom M p m (liftMonoidHom p M M (.id M) (coeffMonoidHom M p 0 f)) ^ p ^ m =
      coeffMonoidHom M p m f ^ p ^ m
    rw [coeffMonoidHom_pow_p_pow_self, coeffMonoidHom_pow_p_pow_self,
      coeffMonoidHom_zero_liftMonoidHom, MonoidHom.id_apply]
  right_inv x := coeffMonoidHom_zero_liftMonoidHom p (.id M) x
  map_mul' := map_mul (coeffMonoidHom M p 0)

/-- Explicit characterization of `Perfection.mulEquivOfPerfectRing` as the multiplicative
equivalence induced by `Perfection.coeffMonoidHom M p 0`. -/
theorem mulEquivOfPerfectRing_def :
    mulEquivOfPerfectRing M p =
      MulEquiv.ofBijective (coeffMonoidHom M p 0) ((bijective_coeffMonoidHom_iff p 0).mpr ‹_›) :=
  MulEquiv.ext fun _ ↦ rfl

/-- Applying `Perfection.mulEquivOfPerfectRing M p` evaluates `Perfection.coeffMonoidHom M p 0`. -/
@[simp, grind =]
theorem mulEquivOfPerfectRing_apply (f : Perfection M p) :
    mulEquivOfPerfectRing M p f = coeffMonoidHom M p 0 f :=
  rfl

/-- The `n`-th coordinate of `(Perfection.mulEquivOfPerfectRing M p).symm x` is the unique
`p ^ n`-th root `(powMulEquiv M (p ^ n)).symm x`. -/
@[simp, grind =]
theorem mulEquivOfPerfectRing_symm_coeffMonoidHom (x : M) (n : ℕ) :
    coeffMonoidHom M p n ((mulEquivOfPerfectRing M p).symm x) =
      (powMulEquiv M (p ^ n)).symm x :=
  rfl

/-- For a commutative monoid `M` satisfying `PerfectRing M p` and any `n : ℕ`, the `n`-th
coordinate homomorphism `Perfection.coeffMonoidHom M p n` induces a multiplicative equivalence
`Perfection M p ≃* M`. -/
@[expose] noncomputable def coeffMulEquivOfPerfectRing (n : ℕ) : Perfection M p ≃* M :=
  MulEquiv.ofBijective (coeffMonoidHom M p n) ((bijective_coeffMonoidHom_iff p n).mpr ‹_›)

/-- Explicit unfolding equation for `Perfection.coeffMulEquivOfPerfectRing`. -/
theorem coeffMulEquivOfPerfectRing_def (n : ℕ) :
    coeffMulEquivOfPerfectRing M p n =
      MulEquiv.ofBijective (coeffMonoidHom M p n) ((bijective_coeffMonoidHom_iff p n).mpr ‹_›) :=
  rfl

/-- Applying `Perfection.coeffMulEquivOfPerfectRing M p n` evaluates
`Perfection.coeffMonoidHom M p n`. -/
@[simp, grind =]
theorem coeffMulEquivOfPerfectRing_apply (n : ℕ) (f : Perfection M p) :
    coeffMulEquivOfPerfectRing M p n f = coeffMonoidHom M p n f :=
  rfl

/-- Evaluating `Perfection.coeffMonoidHom M p n` on
`(Perfection.coeffMulEquivOfPerfectRing M p n).symm x` recovers `x`. -/
@[simp, grind =]
theorem coeffMonoidHom_coeffMulEquivOfPerfectRing_symm_self (n : ℕ) (x : M) :
    coeffMonoidHom M p n ((coeffMulEquivOfPerfectRing M p n).symm x) = x :=
  (coeffMulEquivOfPerfectRing M p n).apply_symm_apply x

end CommMonoid

section CommSemiring

/-- For a commutative semiring `R` of prime characteristic `p`, the `n`-th coordinate ring
homomorphism `Perfection.coeff R p n` is bijective if and only if `PerfectRing R p` holds. -/
theorem bijective_coeff_iff {R : Type*} [CommSemiring R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (n : ℕ) : Function.Bijective (Perfection.coeff R p n) ↔ PerfectRing R p :=
  bijective_coeffMonoidHom_iff p n

variable (R : Type*) [CommSemiring R] (p : ℕ) [Fact p.Prime] [CharP R p] [PerfectRing R p]

/-- For a perfect commutative semiring `R` of prime characteristic `p`, the zeroth coordinate map
`Perfection.coeff R p 0` and `Perfection.lift p R R (.id R)` form a canonical ring equivalence
`Perfection R p ≃+* R`. -/
@[expose] noncomputable def ringEquivOfPerfectRing : Perfection R p ≃+* R :=
  RingEquiv.ofRingHom (coeff R p 0) (lift p R R (.id R))
    (RingHom.ext fun x ↦ RingHom.congr_fun ((lift p R R).left_inv (.id R)) x)
    (hom_ext p fun f ↦ RingHom.congr_fun ((lift p R R).left_inv (.id R)) (coeff R p 0 f))

/-- Explicit unfolding equation for `Perfection.ringEquivOfPerfectRing`. -/
theorem ringEquivOfPerfectRing_def :
    ringEquivOfPerfectRing R p =
      RingEquiv.ofRingHom (coeff R p 0) (lift p R R (.id R))
        (RingHom.ext fun x ↦ RingHom.congr_fun ((lift p R R).left_inv (.id R)) x)
        (hom_ext p fun f ↦ RingHom.congr_fun ((lift p R R).left_inv (.id R)) (coeff R p 0 f)) :=
  rfl

/-- Applying `Perfection.ringEquivOfPerfectRing R p` evaluates `Perfection.coeff R p 0`. -/
@[simp, grind =]
theorem ringEquivOfPerfectRing_apply (f : Perfection R p) :
    ringEquivOfPerfectRing R p f = coeff R p 0 f :=
  rfl

/-- The `n`-th coordinate of `(Perfection.ringEquivOfPerfectRing R p).symm x` is the `n`-fold
inverse Frobenius image `((frobeniusEquiv R p).symm^[n]) x`. -/
@[simp, grind =]
theorem coeff_ringEquivOfPerfectRing_symm (x : R) (n : ℕ) :
    coeff R p n ((ringEquivOfPerfectRing R p).symm x) =
      ((frobeniusEquiv R p).symm^[n]) x :=
  rfl

/-- For a perfect commutative semiring `R` of prime characteristic `p` and any `n : ℕ`, the `n`-th
coordinate ring homomorphism `Perfection.coeff R p n` induces a ring equivalence
`Perfection R p ≃+* R`. -/
@[expose] noncomputable def coeffRingEquivOfPerfectRing (n : ℕ) : Perfection R p ≃+* R :=
  RingEquiv.ofBijective (coeff R p n) ((bijective_coeff_iff p n).mpr ‹_›)

/-- Explicit unfolding equation for `Perfection.coeffRingEquivOfPerfectRing`. -/
theorem coeffRingEquivOfPerfectRing_def (n : ℕ) :
    coeffRingEquivOfPerfectRing R p n =
      RingEquiv.ofBijective (coeff R p n) ((bijective_coeff_iff p n).mpr ‹_›) :=
  rfl

/-- Applying `Perfection.coeffRingEquivOfPerfectRing R p n` evaluates `Perfection.coeff R p n`. -/
@[simp, grind =]
theorem coeffRingEquivOfPerfectRing_apply (n : ℕ) (f : Perfection R p) :
    coeffRingEquivOfPerfectRing R p n f = coeff R p n f :=
  rfl

/-- Evaluating `Perfection.coeff R p n` on `(Perfection.coeffRingEquivOfPerfectRing R p n).symm x`
recovers `x`. -/
@[simp, grind =]
theorem coeff_coeffRingEquivOfPerfectRing_symm_self (n : ℕ) (x : R) :
    coeff R p n ((coeffRingEquivOfPerfectRing R p n).symm x) = x :=
  (coeffRingEquivOfPerfectRing R p n).apply_symm_apply x

end CommSemiring

end Perfection

section PerfectCore

/-- The **perfect core subring** $\bigcap_{n \ge 0} R^{p^n}$ of a commutative ring `R` of
exponential characteristic `p`, defined as the infimum of the ranges of `iterateFrobenius R p n`. -/
@[expose] def perfectCoreSubring (R : Type*) [CommRing R] (p : ℕ) [ExpChar R p] : Subring R :=
  ⨅ n : ℕ, (iterateFrobenius R p n).range

/-- Explicit unfolding equation for `perfectCoreSubring R p`. -/
theorem perfectCoreSubring_def (R : Type*) [CommRing R] (p : ℕ) [ExpChar R p] :
    perfectCoreSubring R p = ⨅ n : ℕ, (iterateFrobenius R p n).range :=
  rfl

/-- An element `x : R` lies in `perfectCoreSubring R p` if and only if `x` admits a `p ^ n`-th root
in `R` for every `n : ℕ`. -/
@[grind =]
theorem mem_perfectCoreSubring {R : Type*} [CommRing R] {p : ℕ} [ExpChar R p] {x : R} :
    x ∈ perfectCoreSubring R p ↔ ∀ n : ℕ, ∃ y : R, y ^ p ^ n = x := by
  simp [perfectCoreSubring, Subring.mem_iInf, iterateFrobenius_def]

/-- In a commutative ring `R` of exponential characteristic `p`, `perfectCoreSubring R p = ⊤` if and
only if the Frobenius endomorphism `frobenius R p` is surjective. -/
theorem perfectCoreSubring_eq_top_iff {R : Type*} [CommRing R] {p : ℕ} [ExpChar R p] :
    perfectCoreSubring R p = ⊤ ↔ Function.Surjective (frobenius R p) := by
  refine ⟨fun h x ↦ ?_, fun h ↦ top_unique fun x _ ↦ mem_perfectCoreSubring.mpr fun n ↦ ?_⟩
  · have hx : x ∈ perfectCoreSubring R p := h.symm ▸ Subring.mem_top x
    obtain ⟨y, hy⟩ := (mem_perfectCoreSubring.mp hx) 1
    exact ⟨y, by simpa [frobenius_def] using hy⟩
  · obtain ⟨y, hy⟩ := h.iterate n x
    exact ⟨y, by rwa [iterate_frobenius] at hy⟩

/-- Every subring `S` of `R` satisfying `PerfectRing S p` lies inside `perfectCoreSubring R p`. -/
theorem Subring.le_perfectCoreSubring_of_perfectRing {R : Type*} [CommRing R] {p : ℕ}
    [ExpChar R p] (S : Subring R) [PerfectRing S p] : S ≤ perfectCoreSubring R p := by
  refine fun x hx ↦ mem_perfectCoreSubring.mpr fun n ↦ ?_
  obtain ⟨y, hy⟩ := (PerfectRing.bijective_frobenius (R := S) (p := p)).2.iterate n ⟨x, hx⟩
  rw [pow_iterate] at hy
  exact ⟨y.val, congrArg Subtype.val hy⟩

end PerfectCore

section ReducedPerfectCore

namespace Perfection

open _root_.Perfection

/-- Over a reduced commutative ring `R` of prime characteristic `p`, every coordinate map
`Perfection.coeff R p n` is injective. -/
theorem coeff_injective {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p] [IsReduced R]
    (n : ℕ) : Function.Injective (Perfection.coeff R p n) :=
  (injective_iff_map_eq_zero _).mpr fun _ ↦ (coeff_eq_zero_iff n).mp

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] [IsReduced R]

/-- Over a reduced commutative ring `R` of prime characteristic `p`, the image of the zeroth
coordinate map `Perfection.coeff R p 0` coincides with `perfectCoreSubring R p`. -/
theorem range_coeff_zero_eq_perfectCoreSubring :
    (Perfection.coeff R p 0).range = perfectCoreSubring R p := by
  ext x
  rw [RingHom.mem_range, mem_perfectCoreSubring]
  refine ⟨fun ⟨f, hf⟩ n ↦ ⟨coeff R p n f, ?_⟩, fun hx ↦ ?_⟩
  · rw [← hf, ← coeffMonoidHom_eq_coeff, ← coeffMonoidHom_eq_coeff]
    exact coeffMonoidHom_pow_p_pow_self f n
  · choose y hy using hx
    refine ⟨⟨y, fun n ↦ ?_⟩, ?_⟩
    · apply iterateFrobenius_inj R p n
      rw [iterateFrobenius_def, ← pow_mul, ← pow_succ', hy (n + 1), iterateFrobenius_def, hy n]
    · simpa [coeff_mk] using hy 0

/-- Over a reduced commutative ring `R` of prime characteristic `p`, `Perfection.coeff R p 0`
induces a canonical ring isomorphism `Perfection R p ≃+* perfectCoreSubring R p`. -/
@[expose] noncomputable def ringEquivPerfectCoreSubring :
    Perfection R p ≃+* perfectCoreSubring R p :=
  (RingEquiv.ofBijective (Perfection.coeff R p 0).rangeRestrict
    ⟨fun _ _ hxy ↦ coeff_injective 0 (congrArg Subtype.val hxy),
     (Perfection.coeff R p 0).rangeRestrict_surjective⟩).trans
    (RingEquiv.subringCongr (range_coeff_zero_eq_perfectCoreSubring R p))

/-- Explicit unfolding equation for `Perfection.ringEquivPerfectCoreSubring`. -/
theorem ringEquivPerfectCoreSubring_def :
    ringEquivPerfectCoreSubring R p =
      (RingEquiv.ofBijective (Perfection.coeff R p 0).rangeRestrict
        ⟨fun _ _ hxy ↦ coeff_injective 0 (congrArg Subtype.val hxy),
         (Perfection.coeff R p 0).rangeRestrict_surjective⟩).trans
        (RingEquiv.subringCongr (range_coeff_zero_eq_perfectCoreSubring R p)) :=
  rfl

/-- Coercing `Perfection.ringEquivPerfectCoreSubring R p f` to `R` evaluates
`Perfection.coeff R p 0 f`. -/
@[simp, grind =]
theorem coe_ringEquivPerfectCoreSubring_apply (f : Perfection R p) :
    (ringEquivPerfectCoreSubring R p f : R) = Perfection.coeff R p 0 f :=
  rfl

end Perfection

namespace PerfectRing

/-- Over a reduced commutative ring `R` of prime characteristic `p`, `perfectCoreSubring R p` is
itself a perfect ring (and hence the largest perfect subring of `R`). -/
instance instPerfectRingPerfectCoreSubring (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] [IsReduced R] : PerfectRing (perfectCoreSubring R p) p :=
  RingEquiv.perfectRing (Perfection.ringEquivPerfectCoreSubring R p) p

end PerfectRing

end ReducedPerfectCore

/-! ### $F$-surjective colimit collapse -/

section ColimitCollapse

namespace ColimitPerfection

variable (R : Type*) [CommRing R] (p : ℕ) [hp : Fact p.Prime] (hR : (p : R) = 0)

include hR

/-- For any commutative ring `R` in which the prime `p` vanishes, the canonical homomorphism
`TauCeti.ColimitPerfection.of R p hR` is bijective if and only if `PerfectRing R p` holds. -/
theorem bijective_of_iff :
    Function.Bijective (TauCeti.ColimitPerfection.of R p hR) ↔ PerfectRing R p :=
  ⟨fun h ↦ RingEquiv.perfectRing
      (RingEquiv.ofBijective (TauCeti.ColimitPerfection.of R p hR) h).symm p,
    fun _ ↦ TauCeti.ColimitPerfection.of_bijective R p hR⟩

/-- For any commutative ring `R` in which the prime `p` vanishes, the kernel of the canonical map
`TauCeti.ColimitPerfection.of R p hR` equals `nilradical R`. -/
theorem ker_of_eq_nilradical :
    RingHom.ker (TauCeti.ColimitPerfection.of R p hR) = nilradical R := by
  ext x
  rw [RingHom.mem_ker, TauCeti.ColimitPerfection.of_eq_zero_iff, ← mem_pNilradical,
    pNilradical_prime hp.out]

/-- If the `p`-th power map `x ↦ x ^ p` is surjective on a commutative ring `R` with `(p : R) = 0`,
then the canonical map `TauCeti.ColimitPerfection.of R p hR` is surjective. -/
theorem surjective_of_of_surjective_pow (hsurj : Function.Surjective fun x : R ↦ x ^ p) :
    Function.Surjective (TauCeti.ColimitPerfection.of R p hR) := by
  intro z; obtain ⟨n, x, rfl⟩ := TauCeti.ColimitPerfection.exists_eq_mk z
  obtain ⟨y, hy⟩ := hsurj.iterate n x
  rw [pow_iterate] at hy
  exact ⟨y, (TauCeti.ColimitPerfection.of_eq_mk n y).trans (congrArg _ hy)⟩

/-- When `(p : R) = 0` for prime `p` and `x ↦ x ^ p` is surjective on `R`, the canonical map
`TauCeti.ColimitPerfection.of R p hR` induces a ring isomorphism
`R ⧸ nilradical R ≃+* TauCeti.ColimitPerfection R p hR`. -/
@[expose] noncomputable def ringEquivQuotientNilradical
    (hsurj : Function.Surjective fun x : R ↦ x ^ p) :
    R ⧸ nilradical R ≃+* TauCeti.ColimitPerfection R p hR :=
  (Ideal.quotEquivOfEq (ker_of_eq_nilradical R p hR).symm).trans
    (RingHom.quotientKerEquivOfSurjective (surjective_of_of_surjective_pow R p hR hsurj))

/-- Explicit unfolding equation for `PaperLib.ColimitPerfection.ringEquivQuotientNilradical`. -/
theorem ringEquivQuotientNilradical_def (hsurj : Function.Surjective fun x : R ↦ x ^ p) :
    ringEquivQuotientNilradical R p hR hsurj =
      (Ideal.quotEquivOfEq (ker_of_eq_nilradical R p hR).symm).trans
        (RingHom.quotientKerEquivOfSurjective (surjective_of_of_surjective_pow R p hR hsurj)) :=
  rfl

/-- `PaperLib.ColimitPerfection.ringEquivQuotientNilradical` maps the residue class of `x : R`
modulo `nilradical R` to `TauCeti.ColimitPerfection.of R p hR x`. -/
@[simp, grind =]
theorem ringEquivQuotientNilradical_mk (hsurj : Function.Surjective fun x : R ↦ x ^ p) (x : R) :
    ringEquivQuotientNilradical R p hR hsurj (Ideal.Quotient.mk (nilradical R) x) =
      TauCeti.ColimitPerfection.of R p hR x :=
  rfl

/-- When `(p : R) = 0` for prime `p` and `x ↦ x ^ p` is surjective on `R`, the reduced quotient
`R ⧸ nilradical R` satisfies `PerfectRing (R ⧸ nilradical R) p`. -/
theorem perfectRing_quotient_nilradical_of_surjective_pow
    (hsurj : Function.Surjective fun x : R ↦ x ^ p) :
    PerfectRing (R ⧸ nilradical R) p :=
  RingEquiv.perfectRing (ringEquivQuotientNilradical R p hR hsurj).symm p

end ColimitPerfection

namespace PerfectClosure

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- For a commutative ring `R` of prime characteristic `p` with surjective `p`-th power map
`x ↦ x ^ p`, the canonical map `PerfectClosure.of R p` induces a ring isomorphism
`R ⧸ nilradical R ≃+* PerfectClosure R p`. -/
@[expose] noncomputable def ringEquivQuotientNilradical
    (hsurj : Function.Surjective fun x : R ↦ x ^ p) :
    R ⧸ nilradical R ≃+* PerfectClosure R p :=
  (ColimitPerfection.ringEquivQuotientNilradical R p (CharP.cast_eq_zero R p) hsurj).trans
    (TauCeti.ColimitPerfection.ringEquivPerfectClosure R p (CharP.cast_eq_zero R p))

/-- Explicit unfolding equation for `PerfectClosure.ringEquivQuotientNilradical`. -/
theorem ringEquivQuotientNilradical_def (hsurj : Function.Surjective fun x : R ↦ x ^ p) :
    ringEquivQuotientNilradical R p hsurj =
      (ColimitPerfection.ringEquivQuotientNilradical R p
        (CharP.cast_eq_zero R p) hsurj).trans
        (TauCeti.ColimitPerfection.ringEquivPerfectClosure R p (CharP.cast_eq_zero R p)) :=
  rfl

/-- `PerfectClosure.ringEquivQuotientNilradical` sends the residue class of `x : R` modulo
`nilradical R` to `PerfectClosure.of R p x`. -/
@[simp, grind =]
theorem ringEquivQuotientNilradical_mk (hsurj : Function.Surjective fun x : R ↦ x ^ p) (x : R) :
    ringEquivQuotientNilradical R p hsurj (Ideal.Quotient.mk (nilradical R) x) =
      PerfectClosure.of R p x := by
  simp [ringEquivQuotientNilradical]

end PerfectClosure

end ColimitCollapse

/-! ### Concrete nontrivial witnesses -/

section Witnesses

/-- The infinite product ring `ℕ → ZMod 2` is nontrivial and satisfies
`PerfectRing (ℕ → ZMod 2) 2`. -/
theorem perfectRing_nat_pi_zmod_two :
    Nontrivial (ℕ → ZMod 2) ∧ PerfectRing (ℕ → ZMod 2) 2 := by
  have : Fact (Nat.Prime 2) := Fact.mk Nat.prime_two
  exact ⟨inferInstance, Pi.instPerfectRing 2⟩

/-- The polynomial ring `Polynomial (ZMod 2)` is nontrivial and reduced, yet fails
`PerfectRing (Polynomial (ZMod 2)) 2`. -/
theorem not_perfectRing_polynomial_zmod_two :
    Nontrivial (Polynomial (ZMod 2)) ∧ IsReduced (Polynomial (ZMod 2)) ∧
      ¬ PerfectRing (Polynomial (ZMod 2)) 2 := by
  have : Fact (Nat.Prime 2) := Fact.mk Nat.prime_two
  refine ⟨inferInstance, inferInstance, fun h ↦ ?_⟩
  obtain ⟨q, hq⟩ := h.bijective_frobenius.2 Polynomial.X; dsimp only at hq
  have hdeg := congrArg Polynomial.natDegree hq
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X] at hdeg
  omega

/-- The perfect core subring of `Polynomial (ZMod 2)` at exponent `2` is the subring
`Polynomial.C.range` of constant polynomials over `ZMod 2`. -/
theorem perfectCoreSubring_polynomial_zmod_two :
    perfectCoreSubring (Polynomial (ZMod 2)) 2 = Polynomial.C.range := by
  have : Fact (Nat.Prime 2) := Fact.mk Nat.prime_two
  refine le_antisymm (fun f hf ↦ ?_) ?_
  · obtain ⟨g, hg⟩ := (mem_perfectCoreSubring.mp hf) (f.natDegree + 1)
    by_cases hg0 : g.natDegree = 0
    · rw [← hg, Polynomial.eq_C_of_natDegree_eq_zero hg0, ← map_pow]
      exact ⟨_, rfl⟩
    · have hdeg := congrArg Polynomial.natDegree hg
      rw [Polynomial.natDegree_pow] at hdeg
      have := Nat.lt_pow_self (n := f.natDegree + 1) (by decide : 1 < 2)
      have := Nat.le_mul_of_pos_right (2 ^ (f.natDegree + 1)) (Nat.pos_of_ne_zero hg0)
      omega
  · rintro _ ⟨a, rfl⟩
    refine mem_perfectCoreSubring.mpr fun n ↦ ?_
    obtain ⟨b, hb⟩ := (PerfectRing.bijective_frobenius (R := ZMod 2) (p := 2)).2.iterate n a
    rw [pow_iterate] at hb; dsimp only at hb
    exact ⟨Polynomial.C b, by rw [← map_pow, hb]⟩

/-- The perfect core subring of `Polynomial (ZMod 2)` at exponent `2` is strictly smaller than
`⊤`. -/
theorem perfectCoreSubring_polynomial_zmod_two_ne_top :
    perfectCoreSubring (Polynomial (ZMod 2)) 2 ≠ ⊤ := fun h ↦
  have : Fact (Nat.Prime 2) := Fact.mk Nat.prime_two
  not_perfectRing_polynomial_zmod_two.2.2
    (PerfectRing.ofSurjective (Polynomial (ZMod 2)) 2 (perfectCoreSubring_eq_top_iff.mp h))

/-- On the quotient `Q` of `PerfectClosure (Polynomial (ZMod 2)) 2` by the principal ideal generated
by the image of `Polynomial.X`, `Q` is nontrivial and `x ↦ x ^ 2` is surjective on `Q`, yet `Q` is
neither reduced nor perfect (`¬ PerfectRing Q 2`), showing that surjectivity of Frobenius does not
imply perfection without reducedness. -/
theorem exists_surjective_frobenius_not_perfectRing :
    let hp : Fact (Nat.Prime 2) := Fact.mk Nat.prime_two
    let Q := @PerfectClosure (Polynomial (ZMod 2)) _ 2 hp _ ⧸
      Ideal.span {@PerfectClosure.of (Polynomial (ZMod 2)) _ 2 hp _ Polynomial.X}
    Nontrivial Q ∧ Function.Surjective (fun x : Q ↦ x ^ 2) ∧ ¬ IsReduced Q ∧ ¬ PerfectRing Q 2 := by
  have hp : Fact (Nat.Prime 2) := Fact.mk Nat.prime_two
  dsimp only
  set P := PerfectClosure (Polynomial (ZMod 2)) 2
  set x : P := PerfectClosure.of (Polynomial (ZMod 2)) 2 Polynomial.X
  set I : Ideal P := Ideal.span {x}
  set Q := P ⧸ I
  let φ : P →+* ZMod 2 :=
    PerfectClosure.lift (Polynomial (ZMod 2)) 2 (ZMod 2) (Polynomial.evalRingHom 0)
  have hφx : φ x = 0 := by
    have hcomp := RingHom.congr_fun
      ((PerfectClosure.lift (Polynomial (ZMod 2)) 2 (ZMod 2)).left_inv (Polynomial.evalRingHom 0))
      Polynomial.X
    exact hcomp.trans (Polynomial.eval_X (x := (0 : ZMod 2)))
  have hker : ∀ a ∈ I, φ a = 0 := fun a ha ↦
    RingHom.mem_ker.mp ((Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hφx)) ha)
  have hQ_nontriv : Nontrivial Q := (Ideal.Quotient.lift I φ hker).domain_nontrivial
  have hQ_surj : Function.Surjective (fun z : Q ↦ z ^ 2) := fun z ↦ by
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨v, hv⟩ := (PerfectRing.bijective_frobenius (R := P) (p := 2)).2 w
    exact ⟨Ideal.Quotient.mk I v, by dsimp only at hv ⊢; rw [← map_pow, hv]⟩
  let y : P := PerfectClosure.mk (Polynomial (ZMod 2)) 2 (1, Polynomial.X)
  have hy_sq : y ^ 2 = x := by
    change PerfectClosure.mk (Polynomial (ZMod 2)) 2 (1, Polynomial.X) ^ 2 =
      PerfectClosure.mk (Polynomial (ZMod 2)) 2 (0, Polynomial.X)
    rw [PerfectClosure.mk_pow, PerfectClosure.mk_succ_pow]
  have hy_not_mem : y ∉ I := by
    intro hmem
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem
    obtain ⟨⟨n, f⟩, rfl⟩ := PerfectClosure.mk_surjective (Polynomial (ZMod 2)) 2 u
    have hpow : y ^ 2 ^ n = (x * PerfectClosure.mk (Polynomial (ZMod 2)) 2 (n, f)) ^ 2 ^ n :=
      congrArg (· ^ 2 ^ n) hu
    rw [mul_pow] at hpow
    have hy_pow : y ^ 2 ^ n =
        PerfectClosure.mk (Polynomial (ZMod 2)) 2 (1, Polynomial.X ^ 2 ^ n) :=
      PerfectClosure.mk_pow _ _ _ _
    have hx_pow : x ^ 2 ^ n =
        PerfectClosure.mk (Polynomial (ZMod 2)) 2 (0, Polynomial.X ^ 2 ^ n) :=
      PerfectClosure.mk_pow _ _ _ _
    have hu_pow : PerfectClosure.mk (Polynomial (ZMod 2)) 2 (n, f) ^ 2 ^ n =
        PerfectClosure.mk (Polynomial (ZMod 2)) 2 (0, f) := by
      rw [← iterate_frobenius 2 n (PerfectClosure.mk (Polynomial (ZMod 2)) 2 (n, f)),
        PerfectClosure.iterate_frobenius_mk]
      rfl
    rw [hy_pow, hx_pow, hu_pow, PerfectClosure.mk_mul_mk] at hpow
    dsimp only [zero_add, Function.iterate_zero_apply] at hpow
    have hpow2 :
        PerfectClosure.mk (Polynomial (ZMod 2)) 2 (1, Polynomial.X ^ 2 ^ n) ^ 2 =
          PerfectClosure.mk (Polynomial (ZMod 2)) 2 (0, Polynomial.X ^ 2 ^ n * f) ^ 2 :=
      congrArg (· ^ 2) hpow
    rw [PerfectClosure.mk_pow, PerfectClosure.mk_succ_pow, PerfectClosure.mk_pow] at hpow2
    have hpol : (Polynomial.X : Polynomial (ZMod 2)) ^ 2 ^ n =
        ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 ^ n * f) ^ 2 := by
      simpa using (PerfectClosure.eq_iff (Polynomial (ZMod 2)) 2 _ _).mp hpow2
    have hX0 : (Polynomial.X : Polynomial (ZMod 2)) ^ 2 ^ n ≠ 0 :=
      pow_ne_zero (2 ^ n) (Polynomial.X_ne_zero (R := ZMod 2))
    have hf0 : f ≠ 0 := by
      rintro rfl
      simp only [mul_zero, zero_pow (by decide : 2 ≠ 0)] at hpol
      exact hX0 hpol
    have hdeg := congrArg Polynomial.natDegree hpol
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one,
      Polynomial.natDegree_pow, Polynomial.natDegree_mul hX0 hf0,
      Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one] at hdeg
    have hpos : 0 < 2 ^ n := Nat.pos_of_ne_zero (pow_ne_zero n (by decide))
    omega
  have hQ_not_red : ¬ IsReduced Q := by
    intro hred
    apply hy_not_mem
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    refine hred.eq_zero _ ⟨2, ?_⟩
    rw [← map_pow, hy_sq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have hQ_not_perf : ¬ PerfectRing Q 2 := by
    intro hperf
    apply hy_not_mem
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    refine hperf.bijective_frobenius.1 ?_
    dsimp only
    rw [← map_pow, hy_sq, zero_pow (by decide : 2 ≠ 0), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  exact ⟨hQ_nontriv, hQ_surj, hQ_not_red, hQ_not_perf⟩

end Witnesses

end PaperLib
