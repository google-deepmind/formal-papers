module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Artinian.Defs

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Artinian.Module
import TauCeti.LinearAlgebra.End.RangePow

/-!
# Generalized Eigenranges, Shifted Fitting Splitting, and Bézout Spectral Idempotents

This module develops the structural theory of generalized eigenranges, stabilization-based and
finite-length shifted Fitting decompositions, and Bézout coprime polynomial kernel decompositions
and primary spectral idempotents over arbitrary commutative rings:
1. **Generalized eigenranges and unit-separated containment**: membership characterizations,
   boundary evaluations, antitonicity, centralizer and self-invariance, coprimality of powers of
   unit-separated linear polynomials in $R[X]$, and containment
   $E_\nu^l(f) \subseteq R_\mu^k(f)$ whenever $\nu - \mu \in R^\times$.
2. **Stabilized and finite-length shifted Fitting splitting**: extending
   `TauCeti.LinearAlgebra.End.RangePow` with one-step kernel stabilization, kernel-range
   disjointness, and complementary direct-sum decomposition $\ker(g^n) \oplus \mathrm{im}(g^n) = M$
   over general rings; specializing to $g = f - \mu \cdot \mathrm{id}_M$ over commutative rings to
   obtain $M = E_\mu^n(f) \oplus R_\mu^n(f)$ and the restricted linear automorphism on $R_\mu^n(f)$
   without finiteness assumptions; and deducing simultaneous stabilization
   $M = E_\mu^\infty(f) \oplus R_\mu^\infty(f)$ together with the restricted linear automorphism on
   $R_\mu^\infty(f)$ for Noetherian and Artinian modules (including all finite-dimensional vector
   spaces over fields, complementing `Module.End.isNilpotent_restrict_genEigenspace_top`).
3. **Bézout coprime kernel decompositions and primary spectral idempotents**: binary coprime
   polynomial kernel splitting $\ker((pq)(f)) = \ker(p(f)) \oplus \ker(q(f))$ and explicit Bézout
   idempotents $\pi = (vq)(f)$, finite unit-separated generalized-eigenspace independence and
   product-kernel decomposition, polynomial primary spectral projections `primarySpectralProjPoly`
   and `primarySpectralProj` satisfying idempotency, image/kernel identification, pairwise
   orthogonality, resolution of the identity, and centralizer commutation, paired with a
   nontrivial non-domain witness over $\mathbb{Z}/9\mathbb{Z}$ and a sharpness counterexample on
   $\mathbb{Z}/4\mathbb{Z}$ when unit separation is omitted.

## Main declarations

- `LinearMap.ker_pow_add_eq_of_ker_pow_succ_eq`,
  `LinearMap.disjoint_ker_pow_range_pow_of_ker_pow_succ_eq`,
  `LinearMap.isCompl_ker_pow_range_pow_of_stable`: one-step kernel stabilization and stabilized
  Fitting complementation over general rings.
- `Module.End.genEigenrange_zero`, `Module.End.genEigenrange_one`,
  `Module.End.genEigenrange_top`, `Module.End.genEigenrange_anti`,
  `Module.End.mapsTo_genEigenrange_of_comm`, `Module.End.genEigenrange_mem_invtSubmodule`,
  `Module.End.genEigenspace_le_genEigenrange_of_isUnit_sub`: generalized-eigenrange filtration,
  invariance, and unit-separated generalized-eigenspace containment.
- `Module.End.isCompl_genEigenspace_genEigenrange_of_stable`,
  `Module.End.restrictSubSMulGenEigenrangeEquiv`,
  `Module.End.exists_stable_genEigenspace_genEigenrange`,
  `Module.End.isCompl_maxGenEigenspace_genEigenrange_top`,
  `Module.End.restrictSubSMulGenEigenrangeTopEquiv`: stabilized and Noetherian-Artinian shifted
  Fitting splittings and restricted shifted automorphisms.
- `Module.End.disjoint_ker_aeval_of_isCoprime`, `Module.End.ker_aeval_mul_of_isCoprime`,
  `Module.End.ker_aeval_prod_X_sub_C_pow_eq_biSup`,
  `Module.End.supIndep_genEigenspace_of_isUnit_sub`, `Module.End.primarySpectralProjPoly`,
  `Module.End.primarySpectralProj`: Bézout coprime kernel decompositions, unit-separated
  generalized-eigenspace independence, and polynomial primary spectral idempotents.
-/

public section

namespace LinearMap

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- If $\ker(g^{n+1}) = \ker(g^n)$ for an endomorphism $g \in \mathrm{End}_R(M)$ of a left
$R$-module $M$ over a ring $R$, then $\ker(g^{n+m}) = \ker(g^n)$ for every $m \in \mathbb{N}$. -/
theorem ker_pow_add_eq_of_ker_pow_succ_eq {g : Module.End R M} {n : ℕ}
    (hk : ker (g ^ (n + 1)) = ker (g ^ n)) (m : ℕ) :
    ker (g ^ (n + m)) = ker (g ^ n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine le_antisymm (fun x hx ↦ ?_) (g.iterateKer.monotone (Nat.le_add_right n (m + 1)))
    have hgm : (g ^ m) x ∈ ker (g ^ (n + 1)) := by
      rw [mem_ker, ← mul_apply_eq_comp, ← pow_add, show n + 1 + m = n + (m + 1) by omega]
      exact mem_ker.mp hx
    rw [hk] at hgm
    have hnm : x ∈ ker (g ^ (n + m)) := by
      rwa [mem_ker, pow_add, mul_apply_eq_comp, ← mem_ker]
    rwa [ih] at hnm

/-- If $\ker(g^{n+1}) = \ker(g^n)$ for an $R$-linear endomorphism $g \in \mathrm{End}_R(M)$ of a
left $R$-module $M$ over a ring $R$, then $\ker(g^n)$ and $\mathrm{im}(g^n)$ have trivial
intersection. -/
theorem disjoint_ker_pow_range_pow_of_ker_pow_succ_eq {g : Module.End R M} {n : ℕ}
    (hk : ker (g ^ (n + 1)) = ker (g ^ n)) :
    Disjoint (ker (g ^ n)) (range (g ^ n)) := by
  rw [Submodule.disjoint_def]
  rintro x hxk ⟨z, rfl⟩
  have hz : z ∈ ker (g ^ (n + n)) := by
    rw [mem_ker, pow_add, mul_apply_eq_comp]
    exact mem_ker.mp hxk
  rw [ker_pow_add_eq_of_ker_pow_succ_eq hk n] at hz
  exact mem_ker.mp hz

/-- If both $\ker(g^{n+1}) = \ker(g^n)$ and $\mathrm{im}(g^{n+1}) = \mathrm{im}(g^n)$ hold for an
$R$-linear endomorphism $g \in \mathrm{End}_R(M)$ of a left $R$-module $M$ over a ring $R$, then
$\ker(g^n)$ and $\mathrm{im}(g^n)$ are complementary submodules of $M$. -/
theorem isCompl_ker_pow_range_pow_of_stable {g : Module.End R M} {n : ℕ}
    (hk : ker (g ^ (n + 1)) = ker (g ^ n)) (hr : range (g ^ (n + 1)) = range (g ^ n)) :
    IsCompl (ker (g ^ n)) (range (g ^ n)) :=
  ⟨disjoint_ker_pow_range_pow_of_ker_pow_succ_eq hk,
    codisjoint_ker_pow_range_pow_of_range_pow_succ_eq hr⟩

end Ring

end LinearMap

namespace Module.End

open Polynomial

section GenEigenrange

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma aeval_X_sub_C_pow (f : End R M) (μ : R) (m : ℕ) :
    aeval f ((X - C μ) ^ m) = (f - μ • (1 : End R M)) ^ m := by
  simp [Algebra.algebraMap_eq_smul_one]

/-- An element $x \in M$ belongs to the generalized $\mu$-eigenrange $R_\mu^k(f)$ ($k \in
\mathbb{N} \cup \{\infty\}$) if and only if $x \in \mathrm{im}((f - \mu \cdot \mathrm{id}_M)^l)$
for every natural number $l \le k$. -/
theorem mem_genEigenrange {f : End R M} {μ : R} {k : ℕ∞} {x : M} :
    x ∈ f.genEigenrange μ k ↔ ∀ l : ℕ, l ≤ k → x ∈ LinearMap.range ((f - μ • 1) ^ l) := by
  simp [genEigenrange]

/-- At a finite exponent $k \in \mathbb{N}$, membership in $R_\mu^k(f)$ is membership in
$\mathrm{im}((f - \mu \cdot \mathrm{id}_M)^k)$. -/
theorem mem_genEigenrange_nat {f : End R M} {μ : R} {k : ℕ} {x : M} :
    x ∈ f.genEigenrange μ k ↔ x ∈ LinearMap.range ((f - μ • 1) ^ k) := by
  rw [genEigenrange_nat]

/-- An element $x \in M$ belongs to the stable generalized $\mu$-eigenrange $R_\mu^\infty(f)$ if
and only if $x \in \mathrm{im}((f - \mu \cdot \mathrm{id}_M)^k)$ for every $k \in \mathbb{N}$. -/
theorem mem_genEigenrange_top {f : End R M} {μ : R} {x : M} :
    x ∈ f.genEigenrange μ ⊤ ↔ ∀ k : ℕ, x ∈ LinearMap.range ((f - μ • 1) ^ k) := by
  simp [mem_genEigenrange]

/-- The order-$0$ generalized $\mu$-eigenrange $R_\mu^0(f)$ is the whole module $\top$. -/
@[simp]
theorem genEigenrange_zero (f : End R M) (μ : R) : f.genEigenrange μ 0 = ⊤ := by
  rw [← Nat.cast_zero, genEigenrange_nat, pow_zero, End.one_eq_id, LinearMap.range_id]

/-- At scalar $0$ and finite exponent $k \in \mathbb{N}$, $R_0^k(f) = \mathrm{im}(f^k)$. -/
@[simp]
theorem genEigenrange_zero_nat (f : End R M) (k : ℕ) :
    f.genEigenrange 0 k = LinearMap.range (f ^ k) := by
  rw [genEigenrange_nat, zero_smul, sub_zero]

/-- The order-$1$ generalized $\mu$-eigenrange $R_\mu^1(f)$ is $\mathrm{im}(f - \mu \cdot
\mathrm{id}_M)$. -/
@[simp]
theorem genEigenrange_one (f : End R M) (μ : R) :
    f.genEigenrange μ 1 = LinearMap.range (f - μ • 1) := by
  rw [← Nat.cast_one, genEigenrange_nat, pow_one]

/-- For every $k \in \mathbb{N} \cup \{\infty\}$, $R_\mu^k(f)$ is the infimum of the finite-order
generalized eigenranges $R_\mu^l(f)$ over natural numbers $l \le k$. -/
theorem genEigenrange_eq_iInf_genEigenrange_nat (f : End R M) (μ : R) (k : ℕ∞) :
    f.genEigenrange μ k = ⨅ l : {l : ℕ // l ≤ k}, f.genEigenrange μ l := by
  ext x
  simp [mem_genEigenrange, genEigenrange_nat]

/-- The stable generalized $\mu$-eigenrange $R_\mu^\infty(f)$ equals the intersection
$\bigcap_{k \in \mathbb{N}} \mathrm{im}((f - \mu \cdot \mathrm{id}_M)^k)$. -/
theorem genEigenrange_top (f : End R M) (μ : R) :
    f.genEigenrange μ ⊤ = ⨅ k : ℕ, LinearMap.range ((f - μ • 1) ^ k) := by
  ext x
  simp [mem_genEigenrange_top]

/-- The generalized $\mu$-eigenrange filtration $k \mapsto R_\mu^k(f)$ is antitone on
$\mathbb{N} \cup \{\infty\}$. -/
theorem genEigenrange_anti (f : End R M) (μ : R) : Antitone (f.genEigenrange μ) :=
  fun _ _ hk ↦ biInf_mono fun _ hl ↦ hl.trans hk

/-- Any endomorphism $g \in \mathrm{End}_R(M)$ commuting with $f$ maps $R_\mu^k(f)$ into itself for
every $\mu \in R$ and $k \in \mathbb{N} \cup \{\infty\}$. -/
theorem mapsTo_genEigenrange_of_comm {f g : End R M} (h : Commute f g) (μ : R) (k : ℕ∞) :
    Set.MapsTo g (f.genEigenrange μ k) (f.genEigenrange μ k) := by
  intro x hx
  rw [SetLike.mem_coe, mem_genEigenrange] at hx ⊢
  intro l hl
  obtain ⟨y, rfl⟩ := hx l hl
  have hcomm : Commute ((f - μ • (1 : End R M)) ^ l) g :=
    (h.sub_left <| Algebra.commute_algebraMap_left μ g).pow_left l
  exact ⟨g y, LinearMap.congr_fun hcomm.eq y⟩

/-- For every $f \in \mathrm{End}_R(M)$, $\mu \in R$, and $k \in \mathbb{N} \cup \{\infty\}$, the
shifted endomorphism $f - \mu \cdot \mathrm{id}_M$ maps $R_\mu^k(f)$ into itself. -/
theorem mapsTo_sub_smul_genEigenrange (f : End R M) (μ : R) (k : ℕ∞) :
    ∀ x ∈ f.genEigenrange μ k, (f - μ • (1 : End R M)) x ∈ f.genEigenrange μ k :=
  mapsTo_genEigenrange_of_comm (Algebra.mul_sub_algebraMap_commutes f μ) μ k

/-- For every $f \in \mathrm{End}_R(M)$ and $\mu \in R$, $f - \mu \cdot \mathrm{id}_M$ maps the
stable generalized eigenrange $R_\mu^\infty(f)$ into itself. -/
theorem mapsTo_sub_smul_genEigenrange_top (f : End R M) (μ : R) :
    ∀ x ∈ f.genEigenrange μ ⊤, (f - μ • (1 : End R M)) x ∈ f.genEigenrange μ ⊤ :=
  f.mapsTo_sub_smul_genEigenrange μ ⊤

/-- Every generalized eigenrange $R_\mu^k(f)$ ($k \in \mathbb{N} \cup \{\infty\}$) is an
$f$-invariant submodule of $M$. -/
theorem genEigenrange_mem_invtSubmodule (f : End R M) (μ : R) (k : ℕ∞) :
    f.genEigenrange μ k ∈ f.invtSubmodule :=
  (f.mem_invtSubmodule_iff_forall_mem_of_mem).mpr
    (mapsTo_genEigenrange_of_comm (Commute.refl f) μ k)

/-- Over any commutative ring $R$, an endomorphism $f \in \mathrm{End}_R(M)$ maps every generalized
eigenrange $R_\mu^k(f)$ ($k \in \mathbb{N} \cup \{\infty\}$) into itself. -/
theorem map_genEigenrange_le_of_commRing (f : End R M) (μ : R) (k : ℕ∞) :
    Submodule.map f (f.genEigenrange μ k) ≤ f.genEigenrange μ k :=
  Submodule.map_le_iff_le_comap.mpr (f.genEigenrange_mem_invtSubmodule μ k)

/-- If $\nu - \mu \in R^\times$ is a unit in a commutative ring $R$, then $(X - \mu)^m$ and
$(X - \nu)^r$ are coprime in $R[X]$ for all $m, r \in \mathbb{N}$. -/
theorem isCoprime_X_sub_C_pow_of_isUnit_sub {μ ν : R} (h : IsUnit (ν - μ)) (m r : ℕ) :
    IsCoprime ((X - C μ) ^ m) ((X - C ν) ^ r) :=
  (isCoprime_X_sub_C_of_isUnit_sub h).symm.pow

/-- If $\nu - \mu \in R^\times$ is a unit in a commutative ring $R$, then every generalized
$\nu$-eigenspace $E_\nu^l(f)$ is contained in every generalized $\mu$-eigenrange $R_\mu^k(f)$ for
all $k, l \in \mathbb{N} \cup \{\infty\}$. -/
theorem genEigenspace_le_genEigenrange_of_isUnit_sub (f : End R M) {μ ν : R}
    (h : IsUnit (ν - μ)) (k l : ℕ∞) :
    f.genEigenspace ν l ≤ f.genEigenrange μ k := by
  intro x hx
  obtain ⟨r, -, hxr⟩ := mem_genEigenspace.mp hx
  rw [mem_genEigenrange]
  intro m _
  obtain ⟨u, v, huv⟩ := isCoprime_X_sub_C_pow_of_isUnit_sub h m r
  have hid := LinearMap.congr_fun (congrArg (aeval f) huv) x
  rw [map_add, map_mul, map_mul, map_one, aeval_X_sub_C_pow, aeval_X_sub_C_pow,
    LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, one_apply_eq_self,
    LinearMap.mem_ker.mp hxr, map_zero, add_zero] at hid
  have hcomm : Commute (aeval f u) ((f - μ • (1 : End R M)) ^ m) := by
    rw [← aeval_X_sub_C_pow]
    exact (Commute.all u ((X - C μ) ^ m)).map (aeval f)
  exact ⟨(aeval f u) x, (LinearMap.congr_fun hcomm.eq.symm x).trans hid⟩

/-- If $\nu - \mu \in R^\times$ is a unit in a commutative ring $R$, then the maximal generalized
$\nu$-eigenspace $E_\nu^\infty(f)$ is contained in the stable generalized $\mu$-eigenrange
$R_\mu^\infty(f)$. -/
theorem maxGenEigenspace_le_genEigenrange_top_of_isUnit_sub (f : End R M) {μ ν : R}
    (h : IsUnit (ν - μ)) :
    f.maxGenEigenspace ν ≤ f.genEigenrange μ ⊤ :=
  f.genEigenspace_le_genEigenrange_of_isUnit_sub h ⊤ ⊤

end GenEigenrange

section ShiftedFitting

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma ker_sub_smul_pow_succ_eq {f : End R M} {μ : R} {n : ℕ}
    (hk : f.genEigenspace μ (n + 1) = f.genEigenspace μ n) :
    LinearMap.ker ((f - μ • (1 : End R M)) ^ (n + 1)) =
      LinearMap.ker ((f - μ • (1 : End R M)) ^ n) := by
  rwa [← Nat.cast_add_one, genEigenspace_nat, genEigenspace_nat] at hk

private lemma range_sub_smul_pow_succ_eq {f : End R M} {μ : R} {n : ℕ}
    (hr : f.genEigenrange μ (n + 1) = f.genEigenrange μ n) :
    LinearMap.range ((f - μ • (1 : End R M)) ^ (n + 1)) =
      LinearMap.range ((f - μ • (1 : End R M)) ^ n) := by
  rwa [← Nat.cast_add_one, genEigenrange_nat, genEigenrange_nat] at hr

/-- If $E_\mu^{n+1}(f) = E_\mu^n(f)$ at a finite index $n \in \mathbb{N}$, then the maximal
generalized $\mu$-eigenspace stabilizes at $n$: $E_\mu^\infty(f) = E_\mu^n(f)$. -/
theorem maxGenEigenspace_eq_of_genEigenspace_succ_eq {f : End R M} {μ : R} {n : ℕ}
    (hk : f.genEigenspace μ (n + 1) = f.genEigenspace μ n) :
    f.maxGenEigenspace μ = f.genEigenspace μ n := by
  refine le_antisymm ?_ (f.genEigenspace_le_maximal μ n)
  rw [maxGenEigenspace, genEigenspace_top]
  refine iSup_le fun m ↦ ?_
  rcases le_or_gt m n with hmn | hnm
  · exact (f.genEigenspace μ).monotone (Nat.cast_le.mpr hmn)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm.le
    rw [genEigenspace_nat, genEigenspace_nat,
      LinearMap.ker_pow_add_eq_of_ker_pow_succ_eq (ker_sub_smul_pow_succ_eq hk) d]

/-- If $R_\mu^{n+1}(f) = R_\mu^n(f)$ at a finite index $n \in \mathbb{N}$, then the stable
generalized $\mu$-eigenrange stabilizes at $n$: $R_\mu^\infty(f) = R_\mu^n(f)$. -/
theorem genEigenrange_top_eq_of_genEigenrange_succ_eq {f : End R M} {μ : R} {n : ℕ}
    (hr : f.genEigenrange μ (n + 1) = f.genEigenrange μ n) :
    f.genEigenrange μ ⊤ = f.genEigenrange μ n := by
  refine le_antisymm (f.genEigenrange_anti μ le_top) ?_
  rw [genEigenrange_top, genEigenrange_nat]
  refine le_iInf fun m ↦ ?_
  rcases le_or_gt m n with hmn | hnm
  · exact (f - μ • 1).iterateRange.monotone hmn
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm.le
    rw [LinearMap.range_pow_add_eq_of_range_pow_succ_eq (range_sub_smul_pow_succ_eq hr) d]

/-- If $E_\mu^{n+1}(f) = E_\mu^n(f)$, then $E_\mu^n(f)$ and $R_\mu^n(f)$ are disjoint submodules of
$M$. -/
theorem disjoint_genEigenspace_genEigenrange_of_genEigenspace_succ_eq {f : End R M} {μ : R} {n : ℕ}
    (hk : f.genEigenspace μ (n + 1) = f.genEigenspace μ n) :
    Disjoint (f.genEigenspace μ n) (f.genEigenrange μ n) := by
  rw [genEigenspace_nat, genEigenrange_nat]
  exact LinearMap.disjoint_ker_pow_range_pow_of_ker_pow_succ_eq (ker_sub_smul_pow_succ_eq hk)

/-- If $R_\mu^{n+1}(f) = R_\mu^n(f)$, then $E_\mu^n(f)$ and $R_\mu^n(f)$ span $M$
(`Codisjoint`). -/
theorem codisjoint_genEigenspace_genEigenrange_of_genEigenrange_succ_eq {f : End R M} {μ : R}
    {n : ℕ} (hr : f.genEigenrange μ (n + 1) = f.genEigenrange μ n) :
    Codisjoint (f.genEigenspace μ n) (f.genEigenrange μ n) := by
  rw [genEigenspace_nat, genEigenrange_nat]
  exact LinearMap.codisjoint_ker_pow_range_pow_of_range_pow_succ_eq (range_sub_smul_pow_succ_eq hr)

/-- If both $E_\mu^{n+1}(f) = E_\mu^n(f)$ and $R_\mu^{n+1}(f) = R_\mu^n(f)$ hold at $n \in
\mathbb{N}$, then $E_\mu^n(f)$ and $R_\mu^n(f)$ are complementary submodules of $M$. -/
theorem isCompl_genEigenspace_genEigenrange_of_stable {f : End R M} {μ : R} {n : ℕ}
    (hk : f.genEigenspace μ (n + 1) = f.genEigenspace μ n)
    (hr : f.genEigenrange μ (n + 1) = f.genEigenrange μ n) :
    IsCompl (f.genEigenspace μ n) (f.genEigenrange μ n) :=
  ⟨disjoint_genEigenspace_genEigenrange_of_genEigenspace_succ_eq hk,
    codisjoint_genEigenspace_genEigenrange_of_genEigenrange_succ_eq hr⟩

/-- If both $E_\mu^{n+1}(f) = E_\mu^n(f)$ and $R_\mu^{n+1}(f) = R_\mu^n(f)$ hold at $n \in
\mathbb{N}$, then the restriction of $f - \mu \cdot \mathrm{id}_M$ to $R_\mu^n(f)$ is bijective. -/
theorem bijective_restrict_sub_smul_genEigenrange_of_stable {f : End R M} {μ : R} {n : ℕ}
    (hk : f.genEigenspace μ (n + 1) = f.genEigenspace μ n)
    (hr : f.genEigenrange μ (n + 1) = f.genEigenrange μ n)
    (h : ∀ x ∈ f.genEigenrange μ n, (f - μ • (1 : End R M)) x ∈ f.genEigenrange μ n :=
      f.mapsTo_sub_smul_genEigenrange μ n) :
    Function.Bijective ((f - μ • (1 : End R M)).restrict h) := by
  have hbij := LinearMap.bijective_restrict_range_pow_of_stable (f - μ • (1 : End R M)) n
    (ker_sub_smul_pow_succ_eq hk) (range_sub_smul_pow_succ_eq hr)
  let e : f.genEigenrange μ n ≃ₗ[R] LinearMap.range ((f - μ • (1 : End R M)) ^ n) :=
    LinearEquiv.ofEq _ _ genEigenrange_nat
  have hcomp :
      e.symm ∘ ((f - μ • (1 : End R M)).restrict
        ((f - μ • (1 : End R M)).mapsTo_range_pow n)) ∘ e =
        (f - μ • (1 : End R M)).restrict h := by
    ext x
    rfl
  rw [← hcomp]
  exact e.symm.bijective.comp (hbij.comp e.bijective)

/-- Under stabilization $E_\mu^{n+1}(f) = E_\mu^n(f)$ and $R_\mu^{n+1}(f) = R_\mu^n(f)$, the
shifted endomorphism $f - \mu \cdot \mathrm{id}_M$ restricts to an $R$-linear automorphism of
$R_\mu^n(f)$. -/
noncomputable def restrictSubSMulGenEigenrangeEquiv {f : End R M} {μ : R} {n : ℕ}
    (hk : f.genEigenspace μ (n + 1) = f.genEigenspace μ n)
    (hr : f.genEigenrange μ (n + 1) = f.genEigenrange μ n) :
    f.genEigenrange μ n ≃ₗ[R] f.genEigenrange μ n :=
  LinearEquiv.ofBijective
    ((f - μ • (1 : End R M)).restrict (f.mapsTo_sub_smul_genEigenrange μ n))
    (bijective_restrict_sub_smul_genEigenrange_of_stable hk hr)

/-- Definitional unfolding of `restrictSubSMulGenEigenrangeEquiv`. -/
theorem restrictSubSMulGenEigenrangeEquiv_def {f : End R M} {μ : R} {n : ℕ}
    (hk : f.genEigenspace μ (n + 1) = f.genEigenspace μ n)
    (hr : f.genEigenrange μ (n + 1) = f.genEigenrange μ n) :
    restrictSubSMulGenEigenrangeEquiv hk hr =
      LinearEquiv.ofBijective
        ((f - μ • (1 : End R M)).restrict (f.mapsTo_sub_smul_genEigenrange μ n))
        (bijective_restrict_sub_smul_genEigenrange_of_stable hk hr) := by rfl

/-- Subtype evaluation of `restrictSubSMulGenEigenrangeEquiv`. -/
@[simp]
theorem restrictSubSMulGenEigenrangeEquiv_apply {f : End R M} {μ : R} {n : ℕ}
    (hk : f.genEigenspace μ (n + 1) = f.genEigenspace μ n)
    (hr : f.genEigenrange μ (n + 1) = f.genEigenrange μ n)
    (x : f.genEigenrange μ n) :
    restrictSubSMulGenEigenrangeEquiv hk hr x =
      ⟨(f - μ • (1 : End R M)) x, f.mapsTo_sub_smul_genEigenrange μ n x.val x.property⟩ := by rfl

/-- Coerced evaluation of `restrictSubSMulGenEigenrangeEquiv` in `M`. -/
theorem coe_restrictSubSMulGenEigenrangeEquiv_apply {f : End R M} {μ : R} {n : ℕ}
    (hk : f.genEigenspace μ (n + 1) = f.genEigenspace μ n)
    (hr : f.genEigenrange μ (n + 1) = f.genEigenrange μ n)
    (x : f.genEigenrange μ n) :
    (restrictSubSMulGenEigenrangeEquiv hk hr x : M) = (f - μ • (1 : End R M)) x := by rfl

end ShiftedFitting

section FiniteLengthFitting

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [IsNoetherian R M] [IsArtinian R M]

/-- On a module $M$ that is both Noetherian and Artinian over a commutative ring $R$, every
endomorphism $f \in \mathrm{End}_R(M)$ and scalar $\mu \in R$ admit a finite index $n \in
\mathbb{N}$ at which both the generalized $\mu$-eigenspace chain and the generalized
$\mu$-eigenrange chain have stabilized. -/
theorem exists_stable_genEigenspace_genEigenrange (f : End R M) (μ : R) :
    ∃ n : ℕ, f.genEigenspace μ (n + 1) = f.genEigenspace μ n ∧
      f.genEigenrange μ (n + 1) = f.genEigenrange μ n ∧
      f.maxGenEigenspace μ = f.genEigenspace μ n ∧
      f.genEigenrange μ ⊤ = f.genEigenrange μ n := by
  let g : End R M := f - μ • 1
  obtain ⟨n₁, hn₁⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance g.iterateKer
  obtain ⟨n₂, hn₂⟩ := IsArtinian.monotone_stabilizes g.iterateRange
  let n := max n₁ n₂
  have hk : f.genEigenspace μ (n + 1) = f.genEigenspace μ n := by
    rw [← Nat.cast_add_one, genEigenspace_nat, genEigenspace_nat]
    exact (hn₁ (n + 1) ((le_max_left n₁ n₂).trans (Nat.le_succ n))).symm.trans
      (hn₁ n (le_max_left n₁ n₂))
  have hr : f.genEigenrange μ (n + 1) = f.genEigenrange μ n := by
    rw [← Nat.cast_add_one, genEigenrange_nat, genEigenrange_nat]
    exact (hn₂ (n + 1) ((le_max_right n₁ n₂).trans (Nat.le_succ n))).symm.trans
      (hn₂ n (le_max_right n₁ n₂))
  exact ⟨n, hk, hr, maxGenEigenspace_eq_of_genEigenspace_succ_eq hk,
    genEigenrange_top_eq_of_genEigenrange_succ_eq hr⟩

/-- On a Noetherian and Artinian $R$-module $M$, the maximal generalized $\mu$-eigenspace
$E_\mu^\infty(f)$ and the stable generalized $\mu$-eigenrange $R_\mu^\infty(f)$ are complementary
submodules ($M = E_\mu^\infty(f) \oplus R_\mu^\infty(f)$). -/
theorem isCompl_maxGenEigenspace_genEigenrange_top (f : End R M) (μ : R) :
    IsCompl (f.maxGenEigenspace μ) (f.genEigenrange μ ⊤) := by
  obtain ⟨n, hk, hr, hmax, htop⟩ := f.exists_stable_genEigenspace_genEigenrange μ
  rw [hmax, htop]
  exact isCompl_genEigenspace_genEigenrange_of_stable hk hr

/-- On a Noetherian and Artinian $R$-module $M$, the shifted endomorphism
$f - \mu \cdot \mathrm{id}_M$ restricts to a bijection on the stable generalized $\mu$-eigenrange
$R_\mu^\infty(f)$. -/
theorem bijective_restrict_sub_smul_genEigenrange_top (f : End R M) (μ : R)
    (h : ∀ x ∈ f.genEigenrange μ ⊤, (f - μ • (1 : End R M)) x ∈ f.genEigenrange μ ⊤ :=
      f.mapsTo_sub_smul_genEigenrange_top μ) :
    Function.Bijective ((f - μ • (1 : End R M)).restrict h) := by
  obtain ⟨n, hk, hr, -, htop⟩ := f.exists_stable_genEigenspace_genEigenrange μ
  have hbij := bijective_restrict_sub_smul_genEigenrange_of_stable hk hr
  let e : f.genEigenrange μ ⊤ ≃ₗ[R] f.genEigenrange μ n := LinearEquiv.ofEq _ _ htop
  have hcomp :
      e.symm ∘ ((f - μ • (1 : End R M)).restrict (f.mapsTo_sub_smul_genEigenrange μ n)) ∘ e =
        (f - μ • (1 : End R M)).restrict h := by
    ext x
    rfl
  rw [← hcomp]
  exact e.symm.bijective.comp (hbij.comp e.bijective)

/-- On a Noetherian and Artinian $R$-module $M$, the shifted endomorphism
$f - \mu \cdot \mathrm{id}_M$ restricts to an $R$-linear automorphism of the stable generalized
$\mu$-eigenrange $R_\mu^\infty(f)$. -/
noncomputable def restrictSubSMulGenEigenrangeTopEquiv (f : End R M) (μ : R) :
    f.genEigenrange μ ⊤ ≃ₗ[R] f.genEigenrange μ ⊤ :=
  LinearEquiv.ofBijective
    ((f - μ • (1 : End R M)).restrict (f.mapsTo_sub_smul_genEigenrange_top μ))
    (f.bijective_restrict_sub_smul_genEigenrange_top μ)

/-- Definitional unfolding of `restrictSubSMulGenEigenrangeTopEquiv`. -/
theorem restrictSubSMulGenEigenrangeTopEquiv_def (f : End R M) (μ : R) :
    f.restrictSubSMulGenEigenrangeTopEquiv μ =
      LinearEquiv.ofBijective
        ((f - μ • (1 : End R M)).restrict (f.mapsTo_sub_smul_genEigenrange_top μ))
        (f.bijective_restrict_sub_smul_genEigenrange_top μ) := by rfl

/-- Subtype evaluation of `restrictSubSMulGenEigenrangeTopEquiv`. -/
@[simp]
theorem restrictSubSMulGenEigenrangeTopEquiv_apply (f : End R M) (μ : R)
    (x : f.genEigenrange μ ⊤) :
    f.restrictSubSMulGenEigenrangeTopEquiv μ x =
      ⟨(f - μ • (1 : End R M)) x, f.mapsTo_sub_smul_genEigenrange_top μ x.val x.property⟩ := by rfl

/-- Coerced evaluation of `restrictSubSMulGenEigenrangeTopEquiv` in `M`. -/
theorem coe_restrictSubSMulGenEigenrangeTopEquiv_apply (f : End R M) (μ : R)
    (x : f.genEigenrange μ ⊤) :
    (f.restrictSubSMulGenEigenrangeTopEquiv μ x : M) = (f - μ • (1 : End R M)) x := by rfl

end FiniteLengthFitting

section BezoutCoprime

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If $g \in \mathrm{End}_R(M)$ commutes with $f$, then $g$ commutes with $p(f)$ for every
polynomial $p \in R[X]$. -/
theorem commute_aeval_left {f g : End R M} (h : Commute f g) (p : R[X]) :
    Commute (aeval f p) g := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_left hq
  | monomial n a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (h.pow_left n).smul_left a

/-- For coprime polynomials $p, q \in R[X]$ over a commutative ring $R$ and any endomorphism
$f \in \mathrm{End}_R(M)$, the kernels $\ker(p(f))$ and $\ker(q(f))$ are disjoint. -/
theorem disjoint_ker_aeval_of_isCoprime (f : End R M) {p q : R[X]} (hpq : IsCoprime p q) :
    Disjoint (LinearMap.ker (aeval f p)) (LinearMap.ker (aeval f q)) := by
  obtain ⟨u, v, huv⟩ := hpq
  rw [Submodule.disjoint_def]
  intro x hxp hxq
  have hid := LinearMap.congr_fun (congrArg (aeval f) huv) x
  simpa [map_add, map_mul, mul_apply_eq_comp, LinearMap.mem_ker.mp hxp,
    LinearMap.mem_ker.mp hxq] using hid.symm

/-- For coprime polynomials $p, q \in R[X]$ over a commutative ring $R$ and any endomorphism
$f \in \mathrm{End}_R(M)$, $\ker((pq)(f)) = \ker(p(f)) \sqcup \ker(q(f))$. -/
theorem ker_aeval_mul_of_isCoprime (f : End R M) {p q : R[X]} (hpq : IsCoprime p q) :
    LinearMap.ker (aeval f (p * q)) = LinearMap.ker (aeval f p) ⊔ LinearMap.ker (aeval f q) := by
  refine le_antisymm (fun x hx ↦ ?_) (sup_le (fun x hx ↦ ?_) (fun x hx ↦ ?_))
  · obtain ⟨u, v, huv⟩ := hpq
    have hid := LinearMap.congr_fun (congrArg (aeval f) huv) x
    simp only [map_add, map_one, LinearMap.add_apply, one_apply_eq_self] at hid
    rw [← hid, add_comm]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← map_mul,
        show p * (v * q) = v * (p * q) by ring, map_mul, mul_apply_eq_comp,
        LinearMap.mem_ker.mp hx, map_zero]
    · rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← map_mul,
        show q * (u * p) = u * (p * q) by ring, map_mul, mul_apply_eq_comp,
        LinearMap.mem_ker.mp hx, map_zero]
  · rw [LinearMap.mem_ker, mul_comm, map_mul, mul_apply_eq_comp, LinearMap.mem_ker.mp hx, map_zero]
  · rw [LinearMap.mem_ker, map_mul, mul_apply_eq_comp, LinearMap.mem_ker.mp hx, map_zero]

/-- If $p, q \in R[X]$ are coprime and $(pq)(f) = 0$, then $\ker(p(f))$ and $\ker(q(f))$ are
complementary submodules of $M$. -/
theorem isCompl_ker_aeval_of_isCoprime_of_aeval_mul_eq_zero {f : End R M} {p q : R[X]}
    (hpq : IsCoprime p q) (hf : aeval f (p * q) = 0) :
    IsCompl (LinearMap.ker (aeval f p)) (LinearMap.ker (aeval f q)) := by
  refine ⟨f.disjoint_ker_aeval_of_isCoprime hpq, codisjoint_iff.mpr ?_⟩
  rw [← f.ker_aeval_mul_of_isCoprime hpq, hf, LinearMap.ker_zero]

/-- Given a Bézout identity $u p + v q = 1$ in $R[X]$ and $(pq)(f) = 0$ in $\mathrm{End}_R(M)$,
the polynomial endomorphism $(vq)(f)$ is idempotent. -/
theorem isIdempotentElem_aeval_of_bezout {f : End R M} {p q u v : R[X]}
    (hu : u * p + v * q = 1) (hf : aeval f (p * q) = 0) :
    IsIdempotentElem (aeval f (v * q)) := by
  have hpoly : v * q * (v * q) + u * v * (p * q) = (u * p + v * q) * (v * q) := by ring
  rw [IsIdempotentElem, ← map_mul]
  calc
    aeval f (v * q * (v * q))
      = aeval f (v * q * (v * q)) + aeval f (u * v) * aeval f (p * q) := by simp [hf]
    _ = aeval f (v * q * (v * q) + u * v * (p * q)) := by rw [← map_mul, ← map_add]
    _ = aeval f (v * q) := by rw [hpoly, hu, one_mul]

/-- Given a Bézout identity $u p + v q = 1$ in $R[X]$ and $(pq)(f) = 0$ in $\mathrm{End}_R(M)$,
the image of $(vq)(f)$ equals $\ker(p(f))$. -/
theorem range_aeval_of_bezout {f : End R M} {p q u v : R[X]}
    (hu : u * p + v * q = 1) (hf : aeval f (p * q) = 0) :
    LinearMap.range (aeval f (v * q)) = LinearMap.ker (aeval f p) := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← map_mul,
      show p * (v * q) = v * (p * q) by ring, map_mul, mul_apply_eq_comp, hf,
      LinearMap.zero_apply, map_zero]
  · refine ⟨x, ?_⟩
    have hid := LinearMap.congr_fun (congrArg (aeval f) hu) x
    simpa [map_add, map_mul, mul_apply_eq_comp, LinearMap.mem_ker.mp hx] using hid

/-- Given a Bézout identity $u p + v q = 1$ in $R[X]$ and $(pq)(f) = 0$ in $\mathrm{End}_R(M)$,
the kernel of $(vq)(f)$ equals $\ker(q(f))$. -/
theorem ker_aeval_of_bezout {f : End R M} {p q u v : R[X]}
    (hu : u * p + v * q = 1) (hf : aeval f (p * q) = 0) :
    LinearMap.ker (aeval f (v * q)) = LinearMap.ker (aeval f q) := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · have hid := LinearMap.congr_fun (congrArg (aeval f) hu) x
    simp only [map_add, map_one, LinearMap.add_apply, one_apply_eq_self,
      LinearMap.mem_ker.mp hx, add_zero] at hid
    rw [LinearMap.mem_ker, ← hid, ← mul_apply_eq_comp, ← map_mul,
      show q * (u * p) = u * (p * q) by ring, map_mul, mul_apply_eq_comp, hf,
      LinearMap.zero_apply, map_zero]
  · rw [LinearMap.mem_ker, map_mul, mul_apply_eq_comp, LinearMap.mem_ker.mp hx, map_zero]

/-- If $\nu - \mu \in R^\times$ for every $\nu \in s$ in a finite subset $s \subseteq R$, then
$(X - \mu)^{k(\mu)}$ is coprime to $\prod_{\nu \in s} (X - \nu)^{k(\nu)}$ in $R[X]$ for any
exponent function $k : R \to \mathbb{N}$. -/
theorem isCoprime_X_sub_C_pow_prod {s : Finset R} {μ : R}
    (hsep : ∀ ν ∈ s, IsUnit (ν - μ)) (k : R → ℕ) :
    IsCoprime ((X - C μ) ^ k μ) (∏ ν ∈ s, (X - C ν) ^ k ν) :=
  IsCoprime.prod_right fun ν hν ↦ isCoprime_X_sub_C_pow_of_isUnit_sub (hsep ν hν) (k μ) (k ν)

/-- For a finite subset $s \subseteq R$ whose distinct elements have unit differences in $R$ and any
exponent function $k : R \to \mathbb{N}$, the kernel of $\prod_{\mu \in s} (f - \mu \cdot
\mathrm{id}_M)^{k(\mu)}$ is the supremum $\bigsqcup_{\mu \in s} E_\mu^{k(\mu)}(f)$. -/
theorem ker_aeval_prod_X_sub_C_pow_eq_biSup (f : End R M) (s : Finset R)
    (hs : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν)) (k : R → ℕ) :
    LinearMap.ker (aeval f (∏ μ ∈ s, (X - C μ) ^ k μ)) = ⨆ μ ∈ s, f.genEigenspace μ (k μ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [End.one_eq_id]
  | insert a t hat ih =>
    have hcop : IsCoprime ((X - C a) ^ k a) (∏ ν ∈ t, (X - C ν) ^ k ν) :=
      isCoprime_X_sub_C_pow_prod
        (fun ν hν ↦ hs ν (Finset.mem_insert_of_mem hν) a (Finset.mem_insert_self a t)
          (fun h ↦ hat (h ▸ hν))) k
    have ht : ∀ μ ∈ t, ∀ ν ∈ t, μ ≠ ν → IsUnit (μ - ν) :=
      fun μ hμ ν hν ↦ hs μ (Finset.mem_insert_of_mem hμ) ν (Finset.mem_insert_of_mem hν)
    rw [Finset.prod_insert hat, f.ker_aeval_mul_of_isCoprime hcop, ih ht, Finset.iSup_insert,
      aeval_X_sub_C_pow, ← genEigenspace_nat]

/-- For a finite subset $s \subseteq R$ whose distinct elements have unit differences in $R$ and any
exponent function $k : R \to \mathbb{N}$, the generalized eigenspaces
$\{E_\mu^{k(\mu)}(f)\}_{\mu \in s}$ form a supremum-independent family in the submodule lattice of
$M$. -/
theorem supIndep_genEigenspace_of_isUnit_sub (f : End R M) (s : Finset R)
    (hs : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν)) (k : R → ℕ) :
    s.SupIndep fun μ ↦ f.genEigenspace μ (k μ) := by
  classical
  rw [Finset.supIndep_iff_disjoint_erase]
  intro μ hμ
  have hcop : IsCoprime ((X - C μ) ^ k μ) (∏ ν ∈ s.erase μ, (X - C ν) ^ k ν) :=
    isCoprime_X_sub_C_pow_prod
      (fun ν hν ↦ hs ν (Finset.mem_of_mem_erase hν) μ hμ (Finset.ne_of_mem_erase hν)) k
  have herase : ∀ a ∈ s.erase μ, ∀ b ∈ s.erase μ, a ≠ b → IsUnit (a - b) :=
    fun a ha b hb ↦ hs a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
  rw [Finset.sup_eq_iSup, ← f.ker_aeval_prod_X_sub_C_pow_eq_biSup (s.erase μ) herase k,
    genEigenspace_nat, ← aeval_X_sub_C_pow]
  exact f.disjoint_ker_aeval_of_isCoprime hcop

/-- Given a finite unit-separated subset $s \subseteq R$ and exponent function $k : R \to
\mathbb{N}$, `primarySpectralProjPoly s hs k μ` is the Bézout primary idempotent polynomial in
$R[X]$ equal to $v_\mu \prod_{\nu \in s \setminus \{\mu\}} (X - \nu)^{k(\nu)}$ (where $u_\mu
(X - \mu)^{k(\mu)} + v_\mu \prod_{\nu \in s \setminus \{\mu\}} (X - \nu)^{k(\nu)} = 1$) when
$\mu \in s$, and $0$ when $\mu \notin s$. -/
noncomputable def primarySpectralProjPoly (s : Finset R)
    (hs : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν)) (k : R → ℕ) (μ : R) : R[X] := by
  classical
  exact if hμ : μ ∈ s then
    (isCoprime_X_sub_C_pow_prod (s := s.erase μ)
      (fun ν hν ↦ hs ν (Finset.mem_of_mem_erase hν) μ hμ (Finset.ne_of_mem_erase hν))
      k).choose_spec.choose * ∏ ν ∈ s.erase μ, (X - C ν) ^ k ν
  else 0

/-- Definitional unfolding of `primarySpectralProjPoly`. -/
theorem primarySpectralProjPoly_def (s : Finset R)
    (hs : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν)) (k : R → ℕ) (μ : R) :
    primarySpectralProjPoly s hs k μ =
      (let dec := Classical.decEq R
      if hμ : μ ∈ s then
        (isCoprime_X_sub_C_pow_prod (s := @Finset.erase R dec s μ)
          (fun ν hν ↦ hs ν (@Finset.mem_of_mem_erase R dec _ _ _ hν) μ hμ
            (@Finset.ne_of_mem_erase R dec _ _ _ hν))
          k).choose_spec.choose * ∏ ν ∈ @Finset.erase R dec s μ, (X - C ν) ^ k ν
      else 0) := by rfl

/-- Outside `s`, `primarySpectralProjPoly` vanishes. -/
@[simp, grind =]
theorem primarySpectralProjPoly_of_notMem (s : Finset R)
    (hs : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν)) (k : R → ℕ) {μ : R} (hμ : μ ∉ s) :
    primarySpectralProjPoly s hs k μ = 0 := by
  simp only [primarySpectralProjPoly_def, hμ, ↓reduceDIte]

/-- For $\mu \in s$, `primarySpectralProjPoly s hs k μ` has the form
$v \prod_{\nu \in s \setminus \{\mu\}} (X - \nu)^{k(\nu)}$ with $u, v \in R[X]$ satisfying
$u (X - \mu)^{k(\mu)} + v \prod_{\nu \in s \setminus \{\mu\}} (X - \nu)^{k(\nu)} = 1$. -/
theorem exists_bezout_primarySpectralProjPoly [DecidableEq R] (s : Finset R)
    (hs : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν)) (k : R → ℕ) {μ : R} (hμ : μ ∈ s) :
    ∃ u v : R[X],
      u * (X - C μ) ^ k μ + v * (∏ ν ∈ s.erase μ, (X - C ν) ^ k ν) = 1 ∧
      primarySpectralProjPoly s hs k μ = v * ∏ ν ∈ s.erase μ, (X - C ν) ^ k ν := by
  have herase_eq :
      @Finset.erase R (Classical.decEq R) s μ = s.erase μ := by
    ext ν
    simp only [@Finset.mem_erase R (Classical.decEq R), Finset.mem_erase]
  let hcop := isCoprime_X_sub_C_pow_prod (s := @Finset.erase R (Classical.decEq R) s μ)
    (fun ν hν ↦ hs ν (@Finset.mem_of_mem_erase R (Classical.decEq R) _ _ _ hν) μ hμ
      (@Finset.ne_of_mem_erase R (Classical.decEq R) _ _ _ hν)) k
  set u : R[X] := hcop.choose
  set v : R[X] := hcop.choose_spec.choose
  have huv : u * (X - C μ) ^ k μ +
      v * (∏ ν ∈ @Finset.erase R (Classical.decEq R) s μ, (X - C ν) ^ k ν) = 1 :=
    hcop.choose_spec.choose_spec
  have hpoly : primarySpectralProjPoly s hs k μ =
      v * ∏ ν ∈ @Finset.erase R (Classical.decEq R) s μ, (X - C ν) ^ k ν := by
    simp only [primarySpectralProjPoly_def, hμ, ↓reduceDIte]
    rfl
  rw [herase_eq] at huv hpoly
  exact ⟨u, v, huv, hpoly⟩

/-- The polynomial primary spectral projection endomorphism
$\pi_\mu = P_\mu(f) \in \mathrm{End}_R(M)$ associated to a finite unit-separated subset
$s \subseteq R$, exponent function $k : R \to \mathbb{N}$, and scalar $\mu \in R$. -/
noncomputable def primarySpectralProj (f : End R M) (s : Finset R)
    (hs : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν)) (k : R → ℕ) (μ : R) : End R M :=
  aeval f (primarySpectralProjPoly s hs k μ)

/-- Definitional unfolding of `primarySpectralProj`. -/
theorem primarySpectralProj_def (f : End R M) (s : Finset R)
    (hs : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν)) (k : R → ℕ) (μ : R) :
    f.primarySpectralProj s hs k μ = aeval f (primarySpectralProjPoly s hs k μ) := by rfl

/-- Outside `s`, `primarySpectralProj` is the zero endomorphism. -/
@[simp, grind =]
theorem primarySpectralProj_of_notMem (f : End R M) (s : Finset R)
    (hs : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν)) (k : R → ℕ) {μ : R} (hμ : μ ∉ s) :
    f.primarySpectralProj s hs k μ = 0 := by
  rw [primarySpectralProj_def, primarySpectralProjPoly_of_notMem s hs k hμ, map_zero]

private lemma aeval_mul_erase_eq_zero [DecidableEq R] {f : End R M} {s : Finset R} {k : R → ℕ}
    (hf : aeval f (∏ ν ∈ s, (X - C ν) ^ k ν) = 0) {μ : R} (hμ : μ ∈ s) :
    aeval f ((X - C μ) ^ k μ * ∏ ν ∈ s.erase μ, (X - C ν) ^ k ν) = 0 := by
  rwa [Finset.mul_prod_erase s (fun ν ↦ (X - C ν) ^ k ν) hμ]

/-- When $\prod_{\nu \in s} (f - \nu \cdot \mathrm{id}_M)^{k(\nu)} = 0$, every primary spectral
projection $\pi_\mu$ is an idempotent endomorphism ($\pi_\mu^2 = \pi_\mu$). -/
theorem isIdempotentElem_primarySpectralProj {f : End R M} {s : Finset R}
    (hs : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν)) {k : R → ℕ}
    (hf : aeval f (∏ ν ∈ s, (X - C ν) ^ k ν) = 0) (μ : R) :
    IsIdempotentElem (f.primarySpectralProj s hs k μ) := by
  classical
  by_cases hμ : μ ∈ s
  · obtain ⟨u, v, huv, hP⟩ := exists_bezout_primarySpectralProjPoly s hs k hμ
    rw [primarySpectralProj_def, hP]
    exact isIdempotentElem_aeval_of_bezout huv (aeval_mul_erase_eq_zero hf hμ)
  · rw [primarySpectralProj_of_notMem f s hs k hμ]
    exact IsIdempotentElem.zero

/-- When $\prod_{\nu \in s} (f - \nu \cdot \mathrm{id}_M)^{k(\nu)} = 0$ and $\mu \in s$, the image
of the primary spectral projection $\pi_\mu$ equals $E_\mu^{k(\mu)}(f)$. -/
theorem range_primarySpectralProj {f : End R M} {s : Finset R}
    (hs : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν)) {k : R → ℕ}
    (hf : aeval f (∏ ν ∈ s, (X - C ν) ^ k ν) = 0) {μ : R} (hμ : μ ∈ s) :
    LinearMap.range (f.primarySpectralProj s hs k μ) = f.genEigenspace μ (k μ) := by
  classical
  obtain ⟨u, v, huv, hP⟩ := exists_bezout_primarySpectralProjPoly s hs k hμ
  rw [primarySpectralProj_def, hP, range_aeval_of_bezout huv (aeval_mul_erase_eq_zero hf hμ),
    aeval_X_sub_C_pow, ← genEigenspace_nat]

/-- When $\prod_{\nu \in s} (f - \nu \cdot \mathrm{id}_M)^{k(\nu)} = 0$, the kernel of $\pi_\mu$
for $\mu \in s$ is the supremum $\bigsqcup_{\nu \in s \setminus \{\mu\}} E_\nu^{k(\nu)}(f)$. -/
theorem ker_primarySpectralProj [DecidableEq R] {f : End R M} {s : Finset R}
    (hs : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν)) {k : R → ℕ}
    (hf : aeval f (∏ ν ∈ s, (X - C ν) ^ k ν) = 0) {μ : R} (hμ : μ ∈ s) :
    LinearMap.ker (f.primarySpectralProj s hs k μ) = ⨆ ν ∈ s.erase μ, f.genEigenspace ν (k ν) := by
  obtain ⟨u, v, huv, hP⟩ := exists_bezout_primarySpectralProjPoly s hs k hμ
  have herase : ∀ a ∈ s.erase μ, ∀ b ∈ s.erase μ, a ≠ b → IsUnit (a - b) :=
    fun a ha b hb ↦ hs a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
  rw [primarySpectralProj_def, hP, ker_aeval_of_bezout huv (aeval_mul_erase_eq_zero hf hμ),
    f.ker_aeval_prod_X_sub_C_pow_eq_biSup (s.erase μ) herase k]

/-- Decidable-equality-free form of `ker_primarySpectralProj`: for $\mu \in s$, the kernel of
$\pi_\mu$ equals $\bigsqcup_{\nu \in s,\, \nu \neq \mu} E_\nu^{k(\nu)}(f)$. -/
theorem ker_primarySpectralProj_eq_biSup_ne {f : End R M} {s : Finset R}
    (hs : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν)) {k : R → ℕ}
    (hf : aeval f (∏ ν ∈ s, (X - C ν) ^ k ν) = 0) {μ : R} (hμ : μ ∈ s) :
    LinearMap.ker (f.primarySpectralProj s hs k μ) =
      ⨆ ν ∈ s, ⨆ (_ : ν ≠ μ), f.genEigenspace ν (k ν) := by
  classical
  rw [ker_primarySpectralProj hs hf hμ]
  refine le_antisymm
    (iSup₂_le fun ν hν ↦ le_iSup₂_of_le ν (Finset.mem_of_mem_erase hν)
      (le_iSup_of_le (Finset.ne_of_mem_erase hν) le_rfl))
    (iSup₂_le fun ν hν ↦ iSup_le fun hνμ ↦
      le_biSup (fun c ↦ f.genEigenspace c (k c)) (Finset.mem_erase.mpr ⟨hνμ, hν⟩))

/-- On any $x \in E_\mu^{k(\mu)}(f)$ with $\mu \in s$, the primary spectral projection $\pi_\mu$
acts as the identity. -/
theorem primarySpectralProj_apply_of_mem_genEigenspace {f : End R M} {s : Finset R}
    (hs : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν)) {k : R → ℕ}
    (hf : aeval f (∏ ν ∈ s, (X - C ν) ^ k ν) = 0) {μ : R} (hμ : μ ∈ s)
    {x : M} (hx : x ∈ f.genEigenspace μ (k μ)) :
    f.primarySpectralProj s hs k μ x = x := by
  rw [← range_primarySpectralProj hs hf hμ] at hx
  obtain ⟨y, rfl⟩ := hx
  exact LinearMap.congr_fun (isIdempotentElem_primarySpectralProj hs hf μ).eq y

/-- On any $x \in E_\nu^{k(\nu)}(f)$ with $\nu \in s$ and $\mu \neq \nu$, the primary spectral
projection $\pi_\mu$ vanishes on $x$. -/
theorem primarySpectralProj_apply_eq_zero_of_mem_genEigenspace_of_ne {f : End R M} {s : Finset R}
    (hs : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν)) {k : R → ℕ}
    (hf : aeval f (∏ ν ∈ s, (X - C ν) ^ k ν) = 0) {μ ν : R} (hν : ν ∈ s) (hμν : μ ≠ ν)
    {x : M} (hx : x ∈ f.genEigenspace ν (k ν)) :
    f.primarySpectralProj s hs k μ x = 0 := by
  classical
  by_cases hμ : μ ∈ s
  · refine LinearMap.mem_ker.mp ?_
    rw [ker_primarySpectralProj hs hf hμ]
    exact le_biSup (fun c ↦ f.genEigenspace c (k c))
      (Finset.mem_erase.mpr ⟨hμν.symm, hν⟩) hx
  · simp [hμ]

/-- When $\prod_{\tau \in s} (f - \tau \cdot \mathrm{id}_M)^{k(\tau)} = 0$, distinct primary
spectral projections are pairwise orthogonal ($\pi_\mu \circ \pi_\nu = 0$ for $\mu \neq \nu$). -/
theorem primarySpectralProj_mul_primarySpectralProj_of_ne {f : End R M} {s : Finset R}
    (hs : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν)) {k : R → ℕ}
    (hf : aeval f (∏ τ ∈ s, (X - C τ) ^ k τ) = 0) {μ ν : R} (hμν : μ ≠ ν) :
    f.primarySpectralProj s hs k μ * f.primarySpectralProj s hs k ν = 0 := by
  by_cases hν : ν ∈ s
  · ext x
    rw [mul_apply_eq_comp, LinearMap.zero_apply]
    refine primarySpectralProj_apply_eq_zero_of_mem_genEigenspace_of_ne hs hf hν hμν ?_
    rw [← range_primarySpectralProj hs hf hν]
    exact LinearMap.mem_range_self _ x
  · simp [hν]

/-- When $\prod_{\nu \in s} (f - \nu \cdot \mathrm{id}_M)^{k(\nu)} = 0$, the primary spectral
projections over $s$ sum to the identity endomorphism $\mathrm{id}_M$. -/
theorem sum_primarySpectralProj {f : End R M} {s : Finset R}
    (hs : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν)) {k : R → ℕ}
    (hf : aeval f (∏ ν ∈ s, (X - C ν) ^ k ν) = 0) :
    ∑ μ ∈ s, f.primarySpectralProj s hs k μ = 1 := by
  classical
  have htop : (⨆ ν ∈ s, f.genEigenspace ν (k ν)) = ⊤ := by
    rw [← f.ker_aeval_prod_X_sub_C_pow_eq_biSup s hs k, hf, LinearMap.ker_zero]
  have hker : ∀ ν ∈ s, f.genEigenspace ν (k ν) ≤
      LinearMap.ker ((∑ μ ∈ s, f.primarySpectralProj s hs k μ) - 1) := by
    intro ν hν x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, LinearMap.sum_apply,
      Finset.sum_eq_single_of_mem ν hν,
      primarySpectralProj_apply_of_mem_genEigenspace hs hf hν hx, sub_self]
    intro μ _ hμν
    exact primarySpectralProj_apply_eq_zero_of_mem_genEigenspace_of_ne hs hf hν hμν hx
  have hall : (⊤ : Submodule R M) ≤
      LinearMap.ker ((∑ μ ∈ s, f.primarySpectralProj s hs k μ) - 1) := by
    rw [← htop]
    exact iSup₂_le hker
  ext x
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hall Submodule.mem_top))

/-- Every endomorphism $g \in \mathrm{End}_R(M)$ commuting with $f$ commutes with every polynomial
primary spectral projection $\pi_\mu = P_\mu(f)$. -/
theorem commute_primarySpectralProj_of_commute {f g : End R M} (h : Commute f g) (s : Finset R)
    (hs : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν)) (k : R → ℕ) (μ : R) :
    Commute (f.primarySpectralProj s hs k μ) g :=
  commute_aeval_left h (primarySpectralProjPoly s hs k μ)

end BezoutCoprime

section Witnesses

/-- Non-vacuity witness over the non-domain commutative ring $\mathbb{Z}/9\mathbb{Z}$ on the
nontrivial module $M = \mathbb{Z}/9\mathbb{Z} \times \mathbb{Z}/9\mathbb{Z}$: the base ring
$\mathbb{Z}/9\mathbb{Z}$ is not an integral domain, yet $S = \{0, 1\}$ is unit-separated ($1 - 0 =
1 \in (\mathbb{Z}/9\mathbb{Z})^\times$), and the endomorphism $f(x, y) = (3x, y)$ is annihilated by
$(X - 0)^2 (X - 1)^2$ with genuine order-$2$ generalized $0$-eigenvector $(1, 0) \notin E_0^1(f)$,
nontrivial generalized eigenspaces at both $0$ and $1$, independent generalized eigenspaces, and
orthogonal primary spectral projections summing to $\mathrm{id}_M$. -/
theorem exists_nontrivial_zmod_nine_primarySpectralProj :
    Nontrivial (ZMod 9 × ZMod 9) ∧
      ¬ IsDomain (ZMod 9) ∧
      ∃ (f : End (ZMod 9) (ZMod 9 × ZMod 9)) (s : Finset (ZMod 9))
        (hs : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν)),
        (0 : ZMod 9) ∈ s ∧ (1 : ZMod 9) ∈ s ∧
        f.eigenspace 0 < f.genEigenspace 0 (2 : ℕ) ∧
        f.genEigenspace 1 (2 : ℕ) ≠ ⊥ ∧
        s.SupIndep (fun μ ↦ f.genEigenspace μ (2 : ℕ)) ∧
        Polynomial.aeval f (∏ μ ∈ s, (Polynomial.X - Polynomial.C μ) ^ 2) = 0 ∧
        ∑ μ ∈ s, f.primarySpectralProj s hs (fun _ ↦ 2) μ = 1 := by
  refine ⟨⟨(0, 0), (1, 0), by decide⟩, ?_, ?_⟩
  · intro hdom
    have hmul : (3 : ZMod 9) * 3 = 0 := by decide
    rcases mul_eq_zero.mp hmul with h3 | h3 <;> revert h3 <;> decide
  · let f : End (ZMod 9) (ZMod 9 × ZMod 9) :=
      ((3 : ZMod 9) • (LinearMap.id : End (ZMod 9) (ZMod 9))).prodMap LinearMap.id
    let s : Finset (ZMod 9) := {0, 1}
    have hs : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν) := by
      intro μ hμ ν hν hne
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hμ hν
      rcases hμ with rfl | rfl <;> rcases hν with rfl | rfl
      · exact (hne rfl).elim
      · simp
      · simp
      · exact (hne rfl).elim
    have hf : Polynomial.aeval f (∏ μ ∈ s, (Polynomial.X - Polynomial.C μ) ^ 2) = 0 := by
      have h01 : (0 : ZMod 9) ≠ 1 := by decide
      rw [Finset.prod_pair h01, map_mul, aeval_X_sub_C_pow, aeval_X_sub_C_pow]
      refine LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_
      · simp only [sq, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
          one_apply_eq_self, zero_smul, sub_zero, one_smul, f, LinearMap.prodMap_apply,
          LinearMap.id_apply, smul_eq_mul, LinearMap.zero_apply, Prod.fst_zero]
        calc
          3 * (3 * (3 * (3 * x - x) - (3 * x - x)))
            = (9 : ZMod 9) * (4 * x) := by ring
          _ = 0 := by rw [(by decide : (9 : ZMod 9) = 0), zero_mul]
      · simp [sq, mul_apply_eq_comp, f]
    refine ⟨f, s, hs, by simp [s], by simp [s], ?_, ?_,
      f.supIndep_genEigenspace_of_isUnit_sub s hs (fun _ ↦ 2), hf,
      sum_primarySpectralProj hs hf⟩
    · refine lt_of_le_of_ne (f.eigenspace_le_genEigenspace (by omega)) fun heq ↦ ?_
      have hmem2 : ((1 : ZMod 9), (0 : ZMod 9)) ∈ f.genEigenspace 0 (2 : ℕ) := by
        rw [mem_genEigenspace_nat, LinearMap.mem_ker]
        apply Prod.ext
        · simp only [sq, mul_apply_eq_comp, zero_smul, sub_zero, f, LinearMap.prodMap_apply,
            LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, Prod.fst_zero]
          decide
        · simp [f, sq, mul_apply_eq_comp]
      have hmem1 : ((1 : ZMod 9), (0 : ZMod 9)) ∈ f.eigenspace 0 := heq.symm ▸ hmem2
      rw [mem_eigenspace_iff] at hmem1
      have hcontra : (3 : ZMod 9) = 0 := by
        simpa [f] using congrArg Prod.fst hmem1
      revert hcontra
      decide
    · rw [Submodule.ne_bot_iff]
      refine ⟨(0, 1), ?_, by decide⟩
      rw [mem_genEigenspace_nat, LinearMap.mem_ker]
      ext <;> simp [f, sq, mul_apply_eq_comp]

/-- On the nontrivial module $M = \mathbb{Z}/4\mathbb{Z}$ over $R = \mathbb{Z}/4\mathbb{Z}$, the
nonzero element $2 \in \mathbb{Z}/4\mathbb{Z}$ lies in $E_0^1(0) \cap E_2^1(0)$ for the zero
endomorphism $0 \in \mathrm{End}_{\mathbb{Z}/4\mathbb{Z}}(\mathbb{Z}/4\mathbb{Z})$. -/
theorem mem_eigenspace_zero_inf_two_zmod_four :
    (2 : ZMod 4) ∈
      eigenspace (0 : End (ZMod 4) (ZMod 4)) 0 ⊓ eigenspace (0 : End (ZMod 4) (ZMod 4)) 2 := by
  rw [Submodule.mem_inf, mem_eigenspace_iff, mem_eigenspace_iff]
  refine ⟨by simp, ?_⟩
  change (0 : ZMod 4) = 2 * 2
  decide

/-- Sharpness witness for unit separation: over $R = \mathbb{Z}/4\mathbb{Z}$ (where
$\mathrm{Nontrivial}\;(\mathbb{Z}/4\mathbb{Z})$ holds, $0 \neq 2$, and $0 - 2 \notin
(\mathbb{Z}/4\mathbb{Z})^\times$), the eigenspaces $E_0^1(0)$ and $E_2^1(0)$ of the zero
endomorphism are not disjoint. -/
theorem not_disjoint_eigenspace_zero_zmod_four :
    Nontrivial (ZMod 4) ∧
      (0 : ZMod 4) ≠ 2 ∧
      ¬ IsUnit ((0 : ZMod 4) - 2) ∧
      ¬ Disjoint (eigenspace (0 : End (ZMod 4) (ZMod 4)) 0)
        (eigenspace (0 : End (ZMod 4) (ZMod 4)) 2) := by
  refine ⟨⟨0, 1, by decide⟩, by decide, ?_, fun hdisj ↦ ?_⟩
  · intro hunit
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hunit
    revert v hv
    decide
  · have hzero : (2 : ZMod 4) = 0 :=
      (Submodule.mem_bot (R := ZMod 4)).mp (hdisj.le_bot mem_eigenspace_zero_inf_two_zmod_four)
    revert hzero
    decide

end Witnesses

end Module.End

end
