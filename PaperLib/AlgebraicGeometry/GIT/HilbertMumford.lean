module

public import PaperLib.AlgebraicGeometry.Stability.HilbertMumford

/-!
# The Hilbert–Mumford Numerical Criterion, Maximal Torus Weights, and Binary Forms

This module develops the combinatorial, order-theoretic, and convex-geometric foundations of the
Hilbert–Mumford numerical criterion in Geometric Invariant Theory (GIT):

1. **Minimal and maximal support and state weights**: the Hilbert–Mumford minimal numerical weight
   $\mu(S, \lambda) = \min_{m \in S} \langle m, \lambda \rangle$ and Mumford's dual maximal torus
   weight $\lambda_{\max}(S, \lambda) = \max_{m \in S} \langle m, \lambda \rangle$ on nonempty
   finite supports $S \subseteq M$ and nonzero finitely supported state vectors $x : M \to_0 F$.
2. **Numerical stability predicates**: pairing semistability ($\mu \le 0$), stability
   ($\mu < 0$ on nontrivial cocharacters), strict semistability, instability, and bridges to
   `AlgebraicGeometry.hilbertMumfordWeight`, `AlgebraicGeometry.IsHilbertMumfordSemistable`, and
   `AlgebraicGeometry.IsHilbertMumfordStable`.
3. **Sign duality and convexity**: involution identities relating $\mu$ and $\lambda_{\max}$ under
   negating the weight pairing, scalar extension from integer cocharacter pairings, subadditivity,
   nonnegative homogeneity, and convexity of $\lambda_{\max}(S, -)$ on the cocharacter module.
4. **Opposite cocharacter pairing and the weighted centroid criterion**: inclusion functoriality,
   opposite-sign support characterizations along $\pm \lambda$, and sufficient conditions for
   semistability and stability from $\sum_{m \in S} w(m) \langle m, \lambda \rangle = 0$.
5. **Binary forms on $\mathbb{P}^1$ and quadratic witnesses**: the $\mathrm{SL}_2$ diagonal
   cocharacter pairing $\langle j, r \rangle_d = (d - 2j) r$ on degree-$d$ binary monomials
   $X_0^{d - j} X_1^j$, its bridge to `AlgebraicGeometry.binaryFormWeight`, the half-degree
   criterion, and concrete stable ($X_0^2 + X_1^2$), strictly semistable ($X_0 X_1$), and unstable
   ($X_0^2$) binary quadratic witnesses ($d = 2$).

## Main declarations

* `AlgebraicGeometry.mumfordMinWeight`, `AlgebraicGeometry.mumfordMinStateWeight`:
  the Hilbert–Mumford minimal numerical weight $\mu(S, \lambda)$ and $\mu(x, \lambda)$.
* `AlgebraicGeometry.mumfordMaxWeight`, `AlgebraicGeometry.mumfordStateWeight`:
  Mumford's dual maximal torus weight $\lambda_{\max}(S, \lambda)$ and $\lambda_{\max}(x, \lambda)$.
* `AlgebraicGeometry.IsPairingSemistable`, `AlgebraicGeometry.IsPairingStable`,
  `AlgebraicGeometry.IsPairingStrictlySemistable`, `AlgebraicGeometry.IsPairingUnstable`:
  numerical stability and instability predicates for general pairings, bridged to bilinear pairings
  via `AlgebraicGeometry.hilbertMumfordWeight_eq_mumfordMaxWeight`,
  `AlgebraicGeometry.hilbertMumfordWeight_eq_neg_mumfordMinWeight`,
  `AlgebraicGeometry.isHilbertMumfordSemistable_iff_isPairingSemistable`, and
  `AlgebraicGeometry.isHilbertMumfordStable_iff_isPairingStable`.
* `AlgebraicGeometry.mumfordMaxWeight_eq_neg_mumfordMinWeight`,
  `AlgebraicGeometry.convexOn_mumfordMaxWeight`,
  `AlgebraicGeometry.convexOn_univ_mumfordMaxWeight`: sign duality and convexity on the cocharacter
  module.
* `AlgebraicGeometry.isPairingSemistable_of_sum_weight_eq_zero`,
  `AlgebraicGeometry.isPairingStable_of_sum_weight_eq_zero`: the weighted centroid criterion.
* `AlgebraicGeometry.binaryFormPairing`,
  `AlgebraicGeometry.binaryFormPairing_coe_eq_binaryFormWeight_mul`,
  `AlgebraicGeometry.isPairingSemistable_binaryFormPairing_iff`,
  `AlgebraicGeometry.isPairingStable_binaryFormPairing_iff`,
  `AlgebraicGeometry.stableQuadraticSupport`, `AlgebraicGeometry.stableQuadraticState`,
  `AlgebraicGeometry.strictlySemistableQuadraticSupport`,
  `AlgebraicGeometry.unstableQuadraticSupport`: the half-degree criterion and quadratic witnesses.
-/

@[expose] public section

namespace AlgebraicGeometry

/-! ### Minimal and maximal support and state weights -/

section SupportAndStateWeights

variable {M Λ k : Type*} [LinearOrder k]

/-- Given a weight pairing $\langle \cdot, \cdot \rangle : M \to \Lambda \to k$ into a linearly
ordered type $k$, a nonempty finite support $S \subseteq M$, and $\lambda \in \Lambda$, the
Hilbert–Mumford minimal numerical weight is
$\mu(S, \lambda) = \min_{m \in S} \langle m, \lambda \rangle$. -/
def mumfordMinWeight (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty) (l : Λ) : k :=
  S.inf' hS fun m ↦ pairing m l

/-- Unfolding lemma expressing `AlgebraicGeometry.mumfordMinWeight` as `Finset.inf'` of the weight
pairing over the nonempty support $S$. -/
@[grind =]
theorem mumfordMinWeight_def (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty) (l : Λ) :
    mumfordMinWeight pairing S hS l = S.inf' hS fun m ↦ pairing m l := rfl

/-- For every active weight $m \in S$, $\mu(S, \lambda) \le \langle m, \lambda \rangle$. -/
theorem mumfordMinWeight_le_of_mem (pairing : M → Λ → k) {S : Finset M} (hS : S.Nonempty)
    (l : Λ) {m : M} (hm : m ∈ S) : mumfordMinWeight pairing S hS l ≤ pairing m l :=
  Finset.inf'_le (fun m ↦ pairing m l) hm

/-- Every nonempty finite support $S \subseteq M$ contains $m \in S$ attaining
$\mu(S, \lambda) = \langle m, \lambda \rangle$. -/
theorem exists_mem_mumfordMinWeight_eq (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty)
    (l : Λ) : ∃ m ∈ S, mumfordMinWeight pairing S hS l = pairing m l :=
  Finset.exists_mem_eq_inf' hS fun m ↦ pairing m l

/-- $c \le \mu(S, \lambda)$ holds iff $c \le \langle m, \lambda \rangle$ for all $m \in S$. -/
theorem le_mumfordMinWeight_iff (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty)
    (l : Λ) {c : k} : c ≤ mumfordMinWeight pairing S hS l ↔ ∀ m ∈ S, c ≤ pairing m l :=
  Finset.le_inf'_iff hS fun m ↦ pairing m l

/-- $\mu(S, \lambda) \le c$ holds iff $\langle m, \lambda \rangle \le c$ for some $m \in S$. -/
theorem mumfordMinWeight_le_iff (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty)
    (l : Λ) {c : k} : mumfordMinWeight pairing S hS l ≤ c ↔ ∃ m ∈ S, pairing m l ≤ c :=
  Finset.inf'_le_iff hS

/-- $\mu(S, \lambda) < c$ holds iff $\langle m, \lambda \rangle < c$ for some $m \in S$. -/
theorem mumfordMinWeight_lt_iff (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty)
    (l : Λ) {c : k} : mumfordMinWeight pairing S hS l < c ↔ ∃ m ∈ S, pairing m l < c :=
  Finset.inf'_lt_iff hS

/-- $c < \mu(S, \lambda)$ holds iff $c < \langle m, \lambda \rangle$ for all $m \in S$. -/
theorem lt_mumfordMinWeight_iff (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty)
    (l : Λ) {c : k} : c < mumfordMinWeight pairing S hS l ↔ ∀ m ∈ S, c < pairing m l :=
  Finset.lt_inf'_iff hS

/-- On a singleton support $\{m\}$, $\mu(\{m\}, \lambda) = \langle m, \lambda \rangle$. -/
@[simp, grind =]
theorem mumfordMinWeight_singleton (pairing : M → Λ → k) (m : M) (l : Λ) :
    mumfordMinWeight pairing {m} (Finset.singleton_nonempty m) l = pairing m l :=
  Finset.inf'_singleton fun x ↦ pairing x l

/-- Antimonotonicity of the Hilbert–Mumford minimal weight under support inclusion: if
$S_1 \subseteq S_2$, then $\mu(S_2, \lambda) \le \mu(S_1, \lambda)$. -/
theorem mumfordMinWeight_anti_of_subset (pairing : M → Λ → k) {S₁ S₂ : Finset M}
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (hsub : S₁ ⊆ S₂) (l : Λ) :
    mumfordMinWeight pairing S₂ hS₂ l ≤ mumfordMinWeight pairing S₁ hS₁ l := by
  obtain ⟨m, hm, heq⟩ := exists_mem_mumfordMinWeight_eq pairing S₁ hS₁ l
  rw [heq]; exact mumfordMinWeight_le_of_mem pairing hS₂ l (hsub hm)

/-- The Hilbert–Mumford minimal state weight
$\mu(x, \lambda) = \min\{\langle m, \lambda \rangle \mid x_m \ne 0\}$ of a nonzero finitely
supported state vector $x : M \to_0 F$. -/
def mumfordMinStateWeight {F : Type*} [Zero F] (pairing : M → Λ → k) (x : M →₀ F)
    (hx : x.support.Nonempty) (l : Λ) : k :=
  mumfordMinWeight pairing x.support hx l

/-- Unfolding lemma expressing `AlgebraicGeometry.mumfordMinStateWeight` as `Finset.inf'` of the
weight pairing over the active support of $x$. -/
theorem mumfordMinStateWeight_def {F : Type*} [Zero F] (pairing : M → Λ → k) (x : M →₀ F)
    (hx : x.support.Nonempty) (l : Λ) :
    mumfordMinStateWeight pairing x hx l = x.support.inf' hx fun m ↦ pairing m l := rfl

/-- The Hilbert–Mumford minimal state weight $\mu(x, \lambda)$ equals the minimal support weight
$\mu(\mathrm{supp}(x), \lambda)$ on the active support of $x$. -/
@[simp, grind =]
theorem mumfordMinStateWeight_eq_mumfordMinWeight {F : Type*} [Zero F]
    (pairing : M → Λ → k) (x : M →₀ F) (hx : x.support.Nonempty) (l : Λ) :
    mumfordMinStateWeight pairing x hx l = mumfordMinWeight pairing x.support hx l := rfl

/-- At every coordinate $m \in M$ with $x(m) \ne 0$, the minimal state weight satisfies
$\mu(x, \lambda) \le \langle m, \lambda \rangle$. -/
theorem mumfordMinStateWeight_le_of_apply_ne_zero {F : Type*} [Zero F] (pairing : M → Λ → k)
    {x : M →₀ F} (hx : x.support.Nonempty) (l : Λ) {m : M} (hm : x m ≠ 0) :
    mumfordMinStateWeight pairing x hx l ≤ pairing m l :=
  mumfordMinWeight_le_of_mem pairing hx l (Finsupp.mem_support_iff.mpr hm)

/-- Every nonzero finitely supported state vector $x : M \to_0 F$ has an active coordinate
$m \in M$ with $x(m) \ne 0$ attaining $\mu(x, \lambda) = \langle m, \lambda \rangle$. -/
theorem exists_apply_ne_zero_mumfordMinStateWeight_eq {F : Type*} [Zero F]
    (pairing : M → Λ → k) (x : M →₀ F) (hx : x.support.Nonempty) (l : Λ) :
    ∃ m, x m ≠ 0 ∧ mumfordMinStateWeight pairing x hx l = pairing m l := by
  obtain ⟨m, hm, heq⟩ := exists_mem_mumfordMinWeight_eq pairing x.support hx l
  exact ⟨m, Finsupp.mem_support_iff.mp hm, heq⟩

/-- On a state vector supported at a single coordinate $m$ with nonzero entry $a \ne 0$, the
Hilbert–Mumford minimal state weight equals $\langle m, \lambda \rangle$. -/
theorem mumfordMinStateWeight_single {F : Type*} [Zero F] (pairing : M → Λ → k) (m : M)
    {a : F} (ha : a ≠ 0) (hx : (Finsupp.single m a).support.Nonempty) (l : Λ) :
    mumfordMinStateWeight pairing (Finsupp.single m a) hx l = pairing m l := by
  classical
  have hsup : (Finsupp.single m a).support = {m} := by ext y; simp [ha, eq_comm]
  simp [hsup]

/-- Given a weight pairing $\langle \cdot, \cdot \rangle : M \to \Lambda \to k$ into a linearly
ordered type $k$, a nonempty finite support $S \subseteq M$, and $\lambda \in \Lambda$, Mumford's
maximal torus weight is $\lambda_{\max}(S, \lambda) = \max_{m \in S} \langle m, \lambda \rangle$. -/
def mumfordMaxWeight (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty) (l : Λ) : k :=
  S.sup' hS fun m ↦ pairing m l

/-- Unfolding lemma expressing `AlgebraicGeometry.mumfordMaxWeight` as `Finset.sup'` of the weight
pairing over the nonempty support $S$. -/
@[grind =]
theorem mumfordMaxWeight_def (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty) (l : Λ) :
    mumfordMaxWeight pairing S hS l = S.sup' hS fun m ↦ pairing m l := rfl

/-- For every $m \in S$, $\langle m, \lambda \rangle \le \lambda_{\max}(S, \lambda)$. -/
theorem le_mumfordMaxWeight_of_mem (pairing : M → Λ → k) {S : Finset M} (hS : S.Nonempty) (l : Λ)
    {m : M} (hm : m ∈ S) : pairing m l ≤ mumfordMaxWeight pairing S hS l :=
  Finset.le_sup' (fun m ↦ pairing m l) hm

/-- Every nonempty finite support $S \subseteq M$ contains $m \in S$ attaining
$\lambda_{\max}(S, \lambda) = \langle m, \lambda \rangle$. -/
theorem exists_mem_mumfordMaxWeight_eq (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty)
    (l : Λ) : ∃ m ∈ S, mumfordMaxWeight pairing S hS l = pairing m l :=
  Finset.exists_mem_eq_sup' hS fun m ↦ pairing m l

/-- $\lambda_{\max}(S, \lambda) \le c$ holds iff $\langle m, \lambda \rangle \le c$ for all
$m \in S$. -/
theorem mumfordMaxWeight_le_iff (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty) (l : Λ)
    {c : k} : mumfordMaxWeight pairing S hS l ≤ c ↔ ∀ m ∈ S, pairing m l ≤ c :=
  Finset.sup'_le_iff hS fun m ↦ pairing m l

/-- $c < \lambda_{\max}(S, \lambda)$ holds iff $c < \langle m, \lambda \rangle$ for some
$m \in S$. -/
theorem lt_mumfordMaxWeight_iff (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty) (l : Λ)
    {c : k} : c < mumfordMaxWeight pairing S hS l ↔ ∃ m ∈ S, c < pairing m l :=
  Finset.lt_sup'_iff hS

/-- Singleton evaluation $\lambda_{\max}(\{m\}, \lambda) = \langle m, \lambda \rangle$. -/
@[simp, grind =]
theorem mumfordMaxWeight_singleton (pairing : M → Λ → k) (m : M) (l : Λ) :
    mumfordMaxWeight pairing {m} (Finset.singleton_nonempty m) l = pairing m l :=
  Finset.sup'_singleton fun x ↦ pairing x l

/-- Monotonicity of Mumford's maximal torus weight under support inclusion: if $S_1 \subseteq S_2$,
then $\lambda_{\max}(S_1, \lambda) \le \lambda_{\max}(S_2, \lambda)$. -/
theorem mumfordMaxWeight_mono_of_subset (pairing : M → Λ → k) {S₁ S₂ : Finset M}
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (hsub : S₁ ⊆ S₂) (l : Λ) :
    mumfordMaxWeight pairing S₁ hS₁ l ≤ mumfordMaxWeight pairing S₂ hS₂ l := by
  obtain ⟨m, hm, heq⟩ := exists_mem_mumfordMaxWeight_eq pairing S₁ hS₁ l
  rw [heq]; exact le_mumfordMaxWeight_of_mem pairing hS₂ l (hsub hm)

/-- Evaluation of `AlgebraicGeometry.mumfordMaxWeight` at an explicit maximizing element
$m_0 \in S$. -/
theorem mumfordMaxWeight_eq_of_maximizer (pairing : M → Λ → k) {S : Finset M} (hS : S.Nonempty)
    {l : Λ} {m₀ : M} (hm₀ : m₀ ∈ S) (hmax : ∀ m ∈ S, pairing m l ≤ pairing m₀ l) :
    mumfordMaxWeight pairing S hS l = pairing m₀ l :=
  le_antisymm ((mumfordMaxWeight_le_iff pairing S hS l).mpr hmax)
    (le_mumfordMaxWeight_of_mem pairing hS l hm₀)

/-- Mumford's maximal state weight
$\lambda_{\max}(x, \lambda) = \max\{\langle m, \lambda \rangle \mid x_m \ne 0\}$ of a nonzero
finitely supported state vector $x : M \to_0 F$. -/
def mumfordStateWeight {F : Type*} [Zero F] (pairing : M → Λ → k) (x : M →₀ F)
    (hx : x.support.Nonempty) (l : Λ) : k :=
  mumfordMaxWeight pairing x.support hx l

/-- Unfolding lemma expressing `AlgebraicGeometry.mumfordStateWeight` as `Finset.sup'` of the
weight pairing over the active support of $x$. -/
theorem mumfordStateWeight_def {F : Type*} [Zero F] (pairing : M → Λ → k) (x : M →₀ F)
    (hx : x.support.Nonempty) (l : Λ) :
    mumfordStateWeight pairing x hx l = x.support.sup' hx fun m ↦ pairing m l := rfl

/-- Mumford's maximal state weight $\lambda_{\max}(x, \lambda)$ equals the maximal support weight
$\lambda_{\max}(\mathrm{supp}(x), \lambda)$ on the active support of $x$. -/
@[simp, grind =]
theorem mumfordStateWeight_eq_mumfordMaxWeight {F : Type*} [Zero F] (pairing : M → Λ → k)
    (x : M →₀ F) (hx : x.support.Nonempty) (l : Λ) :
    mumfordStateWeight pairing x hx l = mumfordMaxWeight pairing x.support hx l := rfl

end SupportAndStateWeights

/-! ### Numerical stability, strict semistability, and instability -/

section NumericalStability

variable {M Λ k : Type*} [LinearOrder k] [Zero k]

/-- $\mu(S, \lambda) \le 0$ iff there exists $m \in S$ with $\langle m, \lambda \rangle \le 0$. -/
theorem mumfordMinWeight_nonpos_iff (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty)
    (l : Λ) : mumfordMinWeight pairing S hS l ≤ 0 ↔ ∃ m ∈ S, pairing m l ≤ 0 :=
  mumfordMinWeight_le_iff pairing S hS l

/-- $\mu(S, \lambda) < 0$ iff there exists $m \in S$ with $\langle m, \lambda \rangle < 0$. -/
theorem mumfordMinWeight_neg_iff (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty)
    (l : Λ) : mumfordMinWeight pairing S hS l < 0 ↔ ∃ m ∈ S, pairing m l < 0 :=
  mumfordMinWeight_lt_iff pairing S hS l

/-- $0 < \mu(S, \lambda)$ iff $0 < \langle m, \lambda \rangle$ for all $m \in S$. -/
theorem mumfordMinWeight_pos_iff (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty)
    (l : Λ) : 0 < mumfordMinWeight pairing S hS l ↔ ∀ m ∈ S, 0 < pairing m l :=
  lt_mumfordMinWeight_iff pairing S hS l

/-- $0 \le \mu(S, \lambda)$ iff $0 \le \langle m, \lambda \rangle$ for all $m \in S$. -/
theorem mumfordMinWeight_nonneg_iff (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty)
    (l : Λ) : 0 ≤ mumfordMinWeight pairing S hS l ↔ ∀ m ∈ S, 0 ≤ pairing m l :=
  le_mumfordMinWeight_iff pairing S hS l

/-- A nonempty finite support $S \subseteq M$ is pairing-semistable with respect to
$\langle \cdot, \cdot \rangle : M \to \Lambda \to k$ if $\mu(S, \lambda) \le 0$ for all
$\lambda \in \Lambda$. -/
def IsPairingSemistable (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty) : Prop :=
  ∀ l : Λ, mumfordMinWeight pairing S hS l ≤ 0

/-- Definitional equality characterizing `AlgebraicGeometry.IsPairingSemistable` by
$\mu(S, \lambda) \le 0$ for all $\lambda \in \Lambda$. -/
theorem isPairingSemistable_def (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty) :
    IsPairingSemistable pairing S hS =
      (∀ l : Λ, mumfordMinWeight pairing S hS l ≤ 0) := rfl

/-- A nonempty finite support $S \subseteq M$ is pairing-semistable iff $\mu(S, \lambda) \le 0$ for
all $\lambda \in \Lambda$. -/
@[grind =]
theorem isPairingSemistable_iff (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty) :
    IsPairingSemistable pairing S hS ↔
      ∀ l : Λ, mumfordMinWeight pairing S hS l ≤ 0 := Iff.rfl

/-- A nonempty finite support $S \subseteq M$ is pairing-stable with respect to
$\langle \cdot, \cdot \rangle : M \to \Lambda \to k$ if $\mu(S, \lambda) < 0$ for every nontrivial
cocharacter $\lambda \ne 0$. -/
def IsPairingStable [Zero Λ] (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty) :
    Prop := ∀ l : Λ, l ≠ 0 → mumfordMinWeight pairing S hS l < 0

/-- Definitional equality characterizing `AlgebraicGeometry.IsPairingStable` by
$\mu(S, \lambda) < 0$ for all nontrivial $\lambda \ne 0$. -/
theorem isPairingStable_def [Zero Λ] (pairing : M → Λ → k) (S : Finset M)
    (hS : S.Nonempty) : IsPairingStable pairing S hS =
      (∀ l : Λ, l ≠ 0 → mumfordMinWeight pairing S hS l < 0) := rfl

/-- A nonempty finite support $S \subseteq M$ is pairing-stable iff $\mu(S, \lambda) < 0$ for every
nontrivial $\lambda \ne 0$. -/
@[grind =]
theorem isPairingStable_iff [Zero Λ] (pairing : M → Λ → k) (S : Finset M)
    (hS : S.Nonempty) : IsPairingStable pairing S hS ↔
      ∀ l : Λ, l ≠ 0 → mumfordMinWeight pairing S hS l < 0 := Iff.rfl

/-- A nonempty finite support $S \subseteq M$ is pairing-strictly semistable if it is
semistable and not stable. -/
def IsPairingStrictlySemistable [Zero Λ] (pairing : M → Λ → k) (S : Finset M)
    (hS : S.Nonempty) : Prop :=
  IsPairingSemistable pairing S hS ∧ ¬ IsPairingStable pairing S hS

/-- Definitional equality characterizing `AlgebraicGeometry.IsPairingStrictlySemistable` as
pairing-semistable and not pairing-stable. -/
theorem isPairingStrictlySemistable_def [Zero Λ] (pairing : M → Λ → k) (S : Finset M)
    (hS : S.Nonempty) : IsPairingStrictlySemistable pairing S hS =
      (IsPairingSemistable pairing S hS ∧ ¬ IsPairingStable pairing S hS) := rfl

/-- A nonempty finite support $S \subseteq M$ is pairing-strictly semistable iff it is
pairing-semistable and not pairing-stable. -/
@[grind =]
theorem isPairingStrictlySemistable_iff [Zero Λ] (pairing : M → Λ → k) (S : Finset M)
    (hS : S.Nonempty) : IsPairingStrictlySemistable pairing S hS ↔
      IsPairingSemistable pairing S hS ∧ ¬ IsPairingStable pairing S hS := Iff.rfl

/-- A nonempty finite support $S \subseteq M$ is pairing-unstable if it is not semistable. -/
def IsPairingUnstable (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty) : Prop :=
  ¬ IsPairingSemistable pairing S hS

/-- Definitional equality characterizing `AlgebraicGeometry.IsPairingUnstable` as the negation of
`AlgebraicGeometry.IsPairingSemistable`. -/
theorem isPairingUnstable_def (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty) :
    IsPairingUnstable pairing S hS = ¬ IsPairingSemistable pairing S hS := rfl

/-- A nonempty finite support $S \subseteq M$ is pairing-unstable iff it is not
pairing-semistable. -/
@[grind =]
theorem isPairingUnstable_iff (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty) :
    IsPairingUnstable pairing S hS ↔ ¬ IsPairingSemistable pairing S hS := Iff.rfl

/-- A support $S$ is pairing-unstable iff $0 < \mu(S, \lambda)$ for some $\lambda \in \Lambda$. -/
theorem isPairingUnstable_iff_exists_pos (pairing : M → Λ → k) (S : Finset M)
    (hS : S.Nonempty) : IsPairingUnstable pairing S hS ↔
      ∃ l : Λ, 0 < mumfordMinWeight pairing S hS l := by
  rw [isPairingUnstable_iff, isPairingSemistable_iff]; push Not; rfl

/-- The active support of a nonzero state vector $x : M \to_0 F$ is pairing-semistable iff
$\mu(x, \lambda) \le 0$ for every $\lambda \in \Lambda$. -/
theorem isPairingSemistable_iff_forall_stateWeight {F : Type*} [Zero F]
    (pairing : M → Λ → k) (x : M →₀ F) (hx : x.support.Nonempty) :
    IsPairingSemistable pairing x.support hx ↔
      ∀ l : Λ, mumfordMinStateWeight pairing x hx l ≤ 0 := by
  simp only [isPairingSemistable_iff, mumfordMinStateWeight_eq_mumfordMinWeight]

/-- The active support of a nonzero state vector $x : M \to_0 F$ is pairing-stable iff
$\mu(x, \lambda) < 0$ for every nontrivial cocharacter $\lambda \ne 0$. -/
theorem isPairingStable_iff_forall_stateWeight [Zero Λ] {F : Type*} [Zero F]
    (pairing : M → Λ → k) (x : M →₀ F) (hx : x.support.Nonempty) :
    IsPairingStable pairing x.support hx ↔
      ∀ l : Λ, l ≠ 0 → mumfordMinStateWeight pairing x hx l < 0 := by
  simp only [isPairingStable_iff, mumfordMinStateWeight_eq_mumfordMinWeight]

/-- The active support of a nonzero state vector $x : M \to_0 F$ is pairing-unstable iff
$0 < \mu(x, \lambda)$ for some cocharacter $\lambda \in \Lambda$. -/
theorem isPairingUnstable_iff_exists_stateWeight_pos {F : Type*} [Zero F]
    (pairing : M → Λ → k) (x : M →₀ F) (hx : x.support.Nonempty) :
    IsPairingUnstable pairing x.support hx ↔
      ∃ l : Λ, 0 < mumfordMinStateWeight pairing x hx l := by
  rw [isPairingUnstable_iff_exists_pos]
  simp only [mumfordMinStateWeight_eq_mumfordMinWeight]

/-- If the trivial cocharacter $0 \in \Lambda$ pairs to $0$ with every $m \in S$, then
$\mu(S, 0) = 0$. -/
theorem mumfordMinWeight_zero_of_forall_eq_zero [Zero Λ] (pairing : M → Λ → k) {S : Finset M}
    (hS : S.Nonempty) (hzero : ∀ m ∈ S, pairing m 0 = 0) :
    mumfordMinWeight pairing S hS 0 = 0 := by
  obtain ⟨m, hm, heq⟩ := exists_mem_mumfordMinWeight_eq pairing S hS 0
  rw [heq, hzero m hm]

/-- When the trivial cocharacter $0 \in \Lambda$ pairs to $0$ on $S$, pairing stability of
$S$ implies pairing semistability of $S$. -/
theorem IsPairingStable.isPairingSemistable [Zero Λ] {pairing : M → Λ → k}
    {S : Finset M} {hS : S.Nonempty} (hst : IsPairingStable pairing S hS)
    (hzero : ∀ m ∈ S, pairing m 0 = 0) : IsPairingSemistable pairing S hS := by
  intro l; by_cases hl : l = 0
  · rw [hl, mumfordMinWeight_zero_of_forall_eq_zero pairing hS hzero]
  · exact le_of_lt (hst l hl)

/-- Monotonicity of pairing semistability under support inclusion $S_1 \subseteq S_2$. -/
theorem IsPairingSemistable.mono {pairing : M → Λ → k} {S₁ S₂ : Finset M}
    {hS₁ : S₁.Nonempty} {hS₂ : S₂.Nonempty} (hsub : S₁ ⊆ S₂)
    (hss : IsPairingSemistable pairing S₁ hS₁) :
    IsPairingSemistable pairing S₂ hS₂ :=
  fun l ↦ (mumfordMinWeight_anti_of_subset pairing hS₁ hS₂ hsub l).trans (hss l)

/-- Monotonicity of pairing stability under support inclusion $S_1 \subseteq S_2$. -/
theorem IsPairingStable.mono [Zero Λ] {pairing : M → Λ → k} {S₁ S₂ : Finset M}
    {hS₁ : S₁.Nonempty} {hS₂ : S₂.Nonempty} (hsub : S₁ ⊆ S₂)
    (hst : IsPairingStable pairing S₁ hS₁) : IsPairingStable pairing S₂ hS₂ :=
  fun l hl ↦ (mumfordMinWeight_anti_of_subset pairing hS₁ hS₂ hsub l).trans_lt (hst l hl)

/-- Antimonotonicity of pairing instability under support inclusion $S_1 \subseteq S_2$. -/
theorem IsPairingUnstable.anti {pairing : M → Λ → k} {S₁ S₂ : Finset M}
    {hS₁ : S₁.Nonempty} {hS₂ : S₂.Nonempty} (hsub : S₁ ⊆ S₂)
    (hun : IsPairingUnstable pairing S₂ hS₂) : IsPairingUnstable pairing S₁ hS₁ :=
  fun hss₁ ↦ hun (hss₁.mono hsub)

/-- If a nontrivial cocharacter $\lambda \ne 0$ pairs nonnegatively with every element of $S$, then
$S$ is not pairing-stable. -/
theorem not_isPairingStable_of_nonneg [Zero Λ] {pairing : M → Λ → k} {S : Finset M}
    (hS : S.Nonempty) {l : Λ} (hl : l ≠ 0) (hnonneg : ∀ m ∈ S, 0 ≤ pairing m l) :
    ¬ IsPairingStable pairing S hS :=
  fun hst ↦ not_lt_of_ge ((mumfordMinWeight_nonneg_iff pairing S hS l).mpr hnonneg) (hst l hl)

end NumericalStability

/-! ### Bridges to bilinear Hilbert–Mumford weights and stability -/

section BilinearBridgesOrdered

variable {R M N : Type*} [CommRing R] [LinearOrder R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Bridge expressing `AlgebraicGeometry.hilbertMumfordWeight` as
`AlgebraicGeometry.mumfordMaxWeight` for the negated bilinear pairing. -/
theorem hilbertMumfordWeight_eq_mumfordMaxWeight (B : M →ₗ[R] N →ₗ[R] R) (S : Finset M)
    (hS : S.Nonempty) (l : N) :
    hilbertMumfordWeight B S hS l = mumfordMaxWeight (fun m w ↦ -B m w) S hS l := by
  rw [hilbertMumfordWeight_def, mumfordMaxWeight_def]

end BilinearBridgesOrdered

section BilinearBridgesStrictOrdered

variable {R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Bridge expressing `AlgebraicGeometry.hilbertMumfordWeight` as the negated
`AlgebraicGeometry.mumfordMinWeight` of the bilinear pairing. -/
theorem hilbertMumfordWeight_eq_neg_mumfordMinWeight (B : M →ₗ[R] N →ₗ[R] R) (S : Finset M)
    (hS : S.Nonempty) (l : N) :
    hilbertMumfordWeight B S hS l = -mumfordMinWeight (fun m w ↦ B m w) S hS l := by
  rw [hilbertMumfordWeight_eq_neg_inf', mumfordMinWeight_def]

/-- Equivalence between `AlgebraicGeometry.IsHilbertMumfordSemistable` and
`AlgebraicGeometry.IsPairingSemistable` for a bilinear pairing over a strictly ordered commutative
ring. -/
theorem isHilbertMumfordSemistable_iff_isPairingSemistable (B : M →ₗ[R] N →ₗ[R] R)
    (S : Finset M) : IsHilbertMumfordSemistable B S ↔
      ∃ hS : S.Nonempty, IsPairingSemistable (fun m w ↦ B m w) S hS := by
  rw [isHilbertMumfordSemistable_iff]
  refine ⟨fun ⟨hS, h⟩ ↦ ⟨hS, (isPairingSemistable_iff _ S hS).mpr fun l ↦
      (mumfordMinWeight_le_iff _ S hS l).mpr (h l)⟩,
    fun ⟨hS, h⟩ ↦ ⟨hS, fun l ↦
      (mumfordMinWeight_le_iff _ S hS l).mp ((isPairingSemistable_iff _ S hS).mp h l)⟩⟩

/-- Equivalence between `AlgebraicGeometry.IsHilbertMumfordStable` and
`AlgebraicGeometry.IsPairingStable` for a bilinear pairing over a strictly ordered commutative
ring. -/
theorem isHilbertMumfordStable_iff_isPairingStable (B : M →ₗ[R] N →ₗ[R] R) (S : Finset M) :
    IsHilbertMumfordStable B S ↔
      ∃ hS : S.Nonempty, IsPairingStable (fun m w ↦ B m w) S hS := by
  rw [isHilbertMumfordStable_iff]
  refine ⟨fun ⟨hS, h⟩ ↦ ⟨hS, (isPairingStable_iff _ S hS).mpr fun l hl ↦
      (mumfordMinWeight_lt_iff _ S hS l).mpr (h l hl)⟩,
    fun ⟨hS, h⟩ ↦ ⟨hS, fun l hl ↦
      (mumfordMinWeight_lt_iff _ S hS l).mp ((isPairingStable_iff _ S hS).mp h l hl)⟩⟩

end BilinearBridgesStrictOrdered

/-! ### Sign duality and opposite cocharacter pairings -/

section SignDualityAndOppositeCocharacters

variable {M Λ k : Type*} [AddCommGroup k] [LinearOrder k] [IsOrderedAddMonoid k]

/-- Sign-duality identity expressing Mumford's maximal torus weight as the negation of the
Hilbert–Mumford minimal weight for the negated pairing. -/
theorem mumfordMaxWeight_eq_neg_mumfordMinWeight (pairing : M → Λ → k) (S : Finset M)
    (hS : S.Nonempty) (l : Λ) : mumfordMaxWeight pairing S hS l =
      -mumfordMinWeight (fun m w ↦ -pairing m w) S hS l := by
  apply le_antisymm
  · rw [mumfordMaxWeight_le_iff]; intro m hm
    exact le_neg.mp (mumfordMinWeight_le_of_mem (fun i w ↦ -pairing i w) hS l hm)
  · obtain ⟨m, hm, heq⟩ := exists_mem_mumfordMinWeight_eq (fun i w ↦ -pairing i w) S hS l
    rw [heq, neg_neg]; exact le_mumfordMaxWeight_of_mem pairing hS l hm

/-- Dual identity expressing the Hilbert–Mumford minimal weight as the negation of Mumford's maximal
torus weight for the negated pairing. -/
theorem mumfordMinWeight_eq_neg_mumfordMaxWeight (pairing : M → Λ → k) (S : Finset M)
    (hS : S.Nonempty) (l : Λ) : mumfordMinWeight pairing S hS l =
      -mumfordMaxWeight (fun m w ↦ -pairing m w) S hS l := by
  rw [mumfordMaxWeight_eq_neg_mumfordMinWeight, neg_neg]
  congr 1; ext m w; exact (neg_neg (pairing m w)).symm

/-- Sign-duality identity for finitely supported state weights: $\lambda_{\max}(x, \lambda)$ equals
the negated minimal state weight for $-\langle \cdot, \cdot \rangle$. -/
theorem mumfordStateWeight_eq_neg_mumfordMinStateWeight {F : Type*} [Zero F]
    (pairing : M → Λ → k) (x : M →₀ F) (hx : x.support.Nonempty) (l : Λ) :
    mumfordStateWeight pairing x hx l =
      -mumfordMinStateWeight (fun m w ↦ -pairing m w) x hx l :=
  mumfordMaxWeight_eq_neg_mumfordMinWeight pairing x.support hx l

/-- Dual sign identity for finitely supported state weights: $\mu(x, \lambda)$ equals the negated
maximal state weight for $-\langle \cdot, \cdot \rangle$. -/
theorem mumfordMinStateWeight_eq_neg_mumfordStateWeight {F : Type*} [Zero F]
    (pairing : M → Λ → k) (x : M →₀ F) (hx : x.support.Nonempty) (l : Λ) :
    mumfordMinStateWeight pairing x hx l =
      -mumfordStateWeight (fun m w ↦ -pairing m w) x hx l :=
  mumfordMinWeight_eq_neg_mumfordMaxWeight pairing x.support hx l

/-- Pairing semistability for $-\langle \cdot, \cdot \rangle$ is equivalent to universal
nonnegativity $\lambda_{\max}(S, \lambda) \ge 0$. -/
theorem isPairingSemistable_neg_iff_forall_mumfordMaxWeight_nonneg (pairing : M → Λ → k)
    (S : Finset M) (hS : S.Nonempty) :
    IsPairingSemistable (fun m l ↦ -pairing m l) S hS ↔
      ∀ l : Λ, 0 ≤ mumfordMaxWeight pairing S hS l := by
  rw [isPairingSemistable_iff]
  refine forall_congr' fun l ↦ ?_
  rw [mumfordMaxWeight_eq_neg_mumfordMinWeight, neg_nonneg]

/-- Pairing stability for $-\langle \cdot, \cdot \rangle$ is equivalent to strict
positivity $\lambda_{\max}(S, \lambda) > 0$ on all nonzero cocharacters $\lambda \ne 0$. -/
theorem isPairingStable_neg_iff_forall_mumfordMaxWeight_pos [Zero Λ] (pairing : M → Λ → k)
    (S : Finset M) (hS : S.Nonempty) :
    IsPairingStable (fun m l ↦ -pairing m l) S hS ↔
      ∀ l : Λ, l ≠ 0 → 0 < mumfordMaxWeight pairing S hS l := by
  rw [isPairingStable_iff]
  refine forall_congr' fun l ↦ imp_congr_right fun _ ↦ ?_
  rw [mumfordMaxWeight_eq_neg_mumfordMinWeight, neg_pos]

/-- When $\langle m, -\lambda \rangle = -\langle m, \lambda \rangle$ for all $m \in S$,
$\mu(S, \lambda) \le 0 \land \mu(S, -\lambda) \le 0$ holds iff $S$ contains both a nonpositive and
a nonnegative pairing with $\lambda$. -/
theorem mumfordMinWeight_nonpos_and_neg_nonpos_iff [Neg Λ] (pairing : M → Λ → k)
    (S : Finset M) (hS : S.Nonempty) (l : Λ)
    (hodd : ∀ m ∈ S, pairing m (-l) = -pairing m l) :
    (mumfordMinWeight pairing S hS l ≤ 0 ∧ mumfordMinWeight pairing S hS (-l) ≤ 0) ↔
      (∃ m ∈ S, pairing m l ≤ 0) ∧ (∃ m ∈ S, 0 ≤ pairing m l) := by
  rw [mumfordMinWeight_nonpos_iff, mumfordMinWeight_nonpos_iff]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨m, hm, hle⟩; rw [hodd m hm, neg_nonpos] at hle; exact ⟨m, hm, hle⟩
  · rintro ⟨m, hm, hge⟩; refine ⟨m, hm, ?_⟩; rw [hodd m hm, neg_nonpos]; exact hge

/-- When $\langle m, -\lambda \rangle = -\langle m, \lambda \rangle$ for all $m \in S$,
$\mu(S, \lambda) < 0 \land \mu(S, -\lambda) < 0$ holds iff $S$ contains both a strictly negative
and a strictly positive pairing with $\lambda$. -/
theorem mumfordMinWeight_neg_and_neg_neg_iff [Neg Λ] (pairing : M → Λ → k) (S : Finset M)
    (hS : S.Nonempty) (l : Λ) (hodd : ∀ m ∈ S, pairing m (-l) = -pairing m l) :
    (mumfordMinWeight pairing S hS l < 0 ∧ mumfordMinWeight pairing S hS (-l) < 0) ↔
      (∃ m ∈ S, pairing m l < 0) ∧ (∃ m ∈ S, 0 < pairing m l) := by
  rw [mumfordMinWeight_neg_iff, mumfordMinWeight_neg_iff]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨m, hm, hlt⟩; rw [hodd m hm, neg_neg_iff_pos] at hlt; exact ⟨m, hm, hlt⟩
  · rintro ⟨m, hm, hgt⟩; refine ⟨m, hm, ?_⟩; rw [hodd m hm, neg_neg_iff_pos]; exact hgt

end SignDualityAndOppositeCocharacters

/-! ### Scalar extension, subadditivity, positive homogeneity, and convexity -/

section Subadditivity

variable {M V k : Type*} [Semiring k] [LinearOrder k] [IsOrderedAddMonoid k]
  [AddCommMonoid V] [Module k V]

/-- Subadditivity of `AlgebraicGeometry.mumfordMaxWeight` for $k$-linear forms:
$\lambda_{\max}(S, v + w) \le \lambda_{\max}(S, v) + \lambda_{\max}(S, w)$. -/
theorem mumfordMaxWeight_add_le_of_linear (l : M → V →ₗ[k] k) (S : Finset M) (hS : S.Nonempty)
    (v w : V) : mumfordMaxWeight (fun m x ↦ l m x) S hS (v + w) ≤
      mumfordMaxWeight (fun m x ↦ l m x) S hS v + mumfordMaxWeight (fun m x ↦ l m x) S hS w := by
  rw [mumfordMaxWeight_le_iff]; intro m hm; rw [map_add]
  exact add_le_add (le_mumfordMaxWeight_of_mem (fun i x ↦ l i x) hS v hm)
    (le_mumfordMaxWeight_of_mem (fun i x ↦ l i x) hS w hm)

end Subadditivity

section Convexity

variable {M V k : Type*} [Semiring k] [LinearOrder k] [IsOrderedRing k]
  [AddCommMonoid V] [Module k V]

/-- Nonnegative homogeneity of `AlgebraicGeometry.mumfordMaxWeight` for $k$-linear forms:
$\lambda_{\max}(S, c \cdot v) = c \cdot \lambda_{\max}(S, v)$ for every $c \ge 0$. -/
theorem mumfordMaxWeight_smul_of_nonneg (l : M → V →ₗ[k] k) (S : Finset M) (hS : S.Nonempty)
    {c : k} (hc : 0 ≤ c) (v : V) : mumfordMaxWeight (fun m x ↦ l m x) S hS (c • v) =
      c * mumfordMaxWeight (fun m x ↦ l m x) S hS v := by
  apply le_antisymm
  · rw [mumfordMaxWeight_le_iff]; intro m hm; rw [map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (le_mumfordMaxWeight_of_mem (fun i x ↦ l i x) hS v hm) hc
  · obtain ⟨m, hm, heq⟩ := exists_mem_mumfordMaxWeight_eq (fun i x ↦ l i x) S hS v
    rw [heq, ← smul_eq_mul, ← map_smul]
    exact le_mumfordMaxWeight_of_mem (fun i x ↦ l i x) hS (c • v) hm

/-- For any family of $k$-linear forms $\{l_m\}_{m \in M}$ and nonempty finite support
$S \subseteq M$, `AlgebraicGeometry.mumfordMaxWeight` is convex on every $k$-convex subset
$s \subseteq V$. -/
theorem convexOn_mumfordMaxWeight (l : M → V →ₗ[k] k) (S : Finset M) (hS : S.Nonempty)
    {s : Set V} (hs : Convex k s) :
    ConvexOn k s (mumfordMaxWeight (fun m v ↦ l m v) S hS) := by
  refine ⟨hs, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc
    mumfordMaxWeight (fun m v ↦ l m v) S hS (a • x + b • y) ≤
        mumfordMaxWeight (fun m v ↦ l m v) S hS (a • x) +
          mumfordMaxWeight (fun m v ↦ l m v) S hS (b • y) :=
      mumfordMaxWeight_add_le_of_linear l S hS (a • x) (b • y)
    _ = a • mumfordMaxWeight (fun m v ↦ l m v) S hS x +
          b • mumfordMaxWeight (fun m v ↦ l m v) S hS y := by
      simp only [smul_eq_mul, mumfordMaxWeight_smul_of_nonneg l S hS ha x,
        mumfordMaxWeight_smul_of_nonneg l S hS hb y]

/-- Global convexity of `AlgebraicGeometry.mumfordMaxWeight` on the entire cocharacter module
$V$. -/
theorem convexOn_univ_mumfordMaxWeight (l : M → V →ₗ[k] k) (S : Finset M) (hS : S.Nonempty) :
    ConvexOn k Set.univ (mumfordMaxWeight (fun m v ↦ l m v) S hS) :=
  convexOn_mumfordMaxWeight l S hS convex_univ

end Convexity

section IntCastExtension

variable {M V k : Type*} [Ring k] [LinearOrder k] [IsStrictOrderedRing k]
  [AddCommMonoid V] [Module k V]

/-- Scalar extension of `AlgebraicGeometry.mumfordMaxWeight` from an integer-valued cocharacter
pairing along $\iota : \Lambda_T \to V$ to a family of $k$-linear forms
$\{l_m : V \to_k k\}_{m \in M}$ agreeing with the integer pairing on $\iota(\Lambda_T)$. -/
theorem intCast_mumfordMaxWeight_eq {ΛT : Type*} (pairing : M → ΛT → ℤ) (l : M → V →ₗ[k] k)
    (ι : ΛT → V) (hext : ∀ (m : M) (φ : ΛT), l m (ι φ) = (pairing m φ : k)) (S : Finset M)
    (hS : S.Nonempty) (φ : ΛT) : Int.cast (mumfordMaxWeight pairing S hS φ) =
      mumfordMaxWeight (fun m v ↦ l m v) S hS (ι φ) := by
  apply le_antisymm
  · obtain ⟨m₀, hm₀, heq⟩ := exists_mem_mumfordMaxWeight_eq pairing S hS φ
    rw [heq, ← hext m₀ φ]; exact le_mumfordMaxWeight_of_mem (fun m v ↦ l m v) hS (ι φ) hm₀
  · rw [mumfordMaxWeight_le_iff]; intro m hm; rw [hext m φ]
    exact Int.cast_mono (le_mumfordMaxWeight_of_mem pairing hS φ hm)

end IntCastExtension

/-! ### Weighted centroid criterion -/

section WeightedSumBound

variable {M Λ k : Type*} [Semiring k] [LinearOrder k] [IsOrderedRing k]

/-- For any weight function $w : M \to k$ nonnegative on $S$, the weighted sum of pairings is
bounded below by $(\sum_{m \in S} w(m)) \cdot \mu(S, \lambda)$. -/
theorem le_sum_mul_of_mem_support (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty)
    (w : M → k) (hw : ∀ m ∈ S, 0 ≤ w m) (l : Λ) :
    (∑ m ∈ S, w m) * mumfordMinWeight pairing S hS l ≤ ∑ m ∈ S, w m * pairing m l := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun m hm ↦
    mul_le_mul_of_nonneg_left (mumfordMinWeight_le_of_mem pairing hS l hm) (hw m hm)

end WeightedSumBound

section WeightedCentroidCriterion

variable {M Λ k : Type*} [Semiring k] [LinearOrder k] [IsStrictOrderedRing k]

/-- Weighted centroid criterion for pairing semistability: if $w : M \to k$ is nonnegative
on $S$ with $\sum_{m \in S} w(m) > 0$ and $\sum_{m \in S} w(m) \langle m, \lambda \rangle = 0$ for
all $\lambda \in \Lambda$, then $S$ is pairing-semistable. -/
theorem isPairingSemistable_of_sum_weight_eq_zero (pairing : M → Λ → k) (S : Finset M)
    (hS : S.Nonempty) (w : M → k) (hw : ∀ m ∈ S, 0 ≤ w m) (hw_pos : 0 < ∑ m ∈ S, w m)
    (hcent : ∀ l : Λ, ∑ m ∈ S, w m * pairing m l = 0) :
    IsPairingSemistable pairing S hS := by
  intro l
  have hle := le_sum_mul_of_mem_support pairing S hS w hw l
  rw [hcent l] at hle
  by_contra hpos; push Not at hpos
  exact not_lt_of_ge hle (mul_pos hw_pos hpos)

/-- Weighted centroid criterion for pairing stability: if $w(m) > 0$ for all $m \in S$,
$\sum_{m \in S} w(m) \langle m, \lambda \rangle = 0$ for all $\lambda \in \Lambda$, and every
nontrivial $\lambda \ne 0$ has $\langle m, \lambda \rangle \ne 0$ for some $m \in S$, then $S$ is
pairing-stable. -/
theorem isPairingStable_of_sum_weight_eq_zero [Zero Λ] (pairing : M → Λ → k)
    (S : Finset M) (hS : S.Nonempty) (w : M → k) (hw : ∀ m ∈ S, 0 < w m)
    (hcent : ∀ l : Λ, ∑ m ∈ S, w m * pairing m l = 0)
    (hnondeg : ∀ l : Λ, l ≠ 0 → ∃ m ∈ S, pairing m l ≠ 0) :
    IsPairingStable pairing S hS := by
  intro l hl
  by_contra hge; push Not at hge
  rw [mumfordMinWeight_nonneg_iff] at hge
  obtain ⟨m₀, hm₀, hne⟩ := hnondeg l hl
  have hpos₀ : 0 < pairing m₀ l := lt_of_le_of_ne (hge m₀ hm₀) hne.symm
  have hsum_pos : 0 < ∑ m ∈ S, w m * pairing m l :=
    Finset.sum_pos' (fun m hm ↦ mul_nonneg (hw m hm).le (hge m hm))
      ⟨m₀, hm₀, mul_pos (hw m₀ hm₀) hpos₀⟩
  exact hsum_pos.ne' (hcent l)

end WeightedCentroidCriterion

/-! ### Binary forms on $\mathbb{P}^1$ and concrete quadratic witnesses -/

section BinaryForms

/-- The weight pairing $\langle j, r \rangle_d = (d - 2j) r \in \mathbb{Z}$ of the diagonal
one-parameter subgroup $\mathrm{diag}(t^r, t^{-r})$ in $\mathrm{SL}_2$ acting on the degree-$d$
binary monomial $X_0^{d - j} X_1^j$. -/
def binaryFormPairing (d j : ℕ) (r : ℤ) : ℤ := ((d : ℤ) - 2 * (j : ℤ)) * r

/-- Evaluation formula $\langle j, r \rangle_d = (d - 2j) r$ for
`AlgebraicGeometry.binaryFormPairing`. -/
@[simp, grind =]
theorem binaryFormPairing_apply (d j : ℕ) (r : ℤ) :
    binaryFormPairing d j r = ((d : ℤ) - 2 * (j : ℤ)) * r := rfl

/-- Bridge expressing `AlgebraicGeometry.binaryFormPairing` on `j : Fin (d + 1)` as the product of
`AlgebraicGeometry.binaryFormWeight` and `r`. -/
theorem binaryFormPairing_coe_eq_binaryFormWeight_mul (d : ℕ) (j : Fin (d + 1)) (r : ℤ) :
    binaryFormPairing d j.val r = binaryFormWeight d j * r := by
  rw [binaryFormPairing_apply, binaryFormWeight_apply]

/-- At the trivial cocharacter $r = 0$, `AlgebraicGeometry.binaryFormPairing` vanishes. -/
theorem binaryFormPairing_zero_right (d j : ℕ) : binaryFormPairing d j 0 = 0 := mul_zero _

/-- Negating the cocharacter parameter $r$ negates `AlgebraicGeometry.binaryFormPairing`. -/
theorem binaryFormPairing_neg_right (d j : ℕ) (r : ℤ) :
    binaryFormPairing d j (-r) = -binaryFormPairing d j r := mul_neg _ _

/-- Half-degree criterion for pairing semistability of degree-$d$ binary forms on
$\mathbb{P}^1$: $S \subseteq \mathbb{N}$ is semistable iff $S$ contains indices $j_-, j_+$ with
$2 j_- \le d \le 2 j_+$. -/
theorem isPairingSemistable_binaryFormPairing_iff (d : ℕ) (S : Finset ℕ)
    (hS : S.Nonempty) : IsPairingSemistable (binaryFormPairing d) S hS ↔
      (∃ j ∈ S, 2 * j ≤ d) ∧ (∃ j ∈ S, d ≤ 2 * j) := by
  constructor
  · intro hss
    rcases (mumfordMinWeight_nonpos_iff (binaryFormPairing d) S hS (-1)).mp (hss (-1)) with
      ⟨j₁, hj₁, hle₁⟩
    rcases (mumfordMinWeight_nonpos_iff (binaryFormPairing d) S hS 1).mp (hss 1) with
      ⟨j₂, hj₂, hle₂⟩
    simp only [binaryFormPairing_apply] at hle₁ hle₂
    exact ⟨⟨j₁, hj₁, by omega⟩, ⟨j₂, hj₂, by omega⟩⟩
  · rintro ⟨⟨j₁, hj₁, hle₁⟩, ⟨j₂, hj₂, hle₂⟩⟩ r
    rw [mumfordMinWeight_nonpos_iff]
    rcases le_total 0 r with hr | hr
    · refine ⟨j₂, hj₂, ?_⟩; rw [binaryFormPairing_apply]
      exact mul_nonpos_of_nonpos_of_nonneg (by omega) hr
    · refine ⟨j₁, hj₁, ?_⟩; rw [binaryFormPairing_apply]
      exact mul_nonpos_of_nonneg_of_nonpos (by omega) hr

/-- Half-degree criterion for pairing stability of degree-$d$ binary forms on
$\mathbb{P}^1$: $S \subseteq \mathbb{N}$ is stable iff $S$ contains indices $j_-, j_+$ with
$2 j_- < d < 2 j_+$. -/
theorem isPairingStable_binaryFormPairing_iff (d : ℕ) (S : Finset ℕ) (hS : S.Nonempty) :
    IsPairingStable (binaryFormPairing d) S hS ↔
      (∃ j ∈ S, 2 * j < d) ∧ (∃ j ∈ S, d < 2 * j) := by
  constructor
  · intro hst
    rcases (mumfordMinWeight_neg_iff (binaryFormPairing d) S hS (-1)).mp
        (hst (-1) (by decide)) with ⟨j₁, hj₁, hlt₁⟩
    rcases (mumfordMinWeight_neg_iff (binaryFormPairing d) S hS 1).mp
        (hst 1 (by decide)) with ⟨j₂, hj₂, hlt₂⟩
    simp only [binaryFormPairing_apply] at hlt₁ hlt₂
    exact ⟨⟨j₁, hj₁, by omega⟩, ⟨j₂, hj₂, by omega⟩⟩
  · rintro ⟨⟨j₁, hj₁, hlt₁⟩, ⟨j₂, hj₂, hlt₂⟩⟩ r hr
    rw [mumfordMinWeight_neg_iff]
    rcases lt_trichotomy 0 r with hr_pos | rfl | hr_neg
    · refine ⟨j₂, hj₂, ?_⟩; rw [binaryFormPairing_apply]
      exact mul_neg_of_neg_of_pos (by omega) hr_pos
    · exact False.elim (hr rfl)
    · refine ⟨j₁, hj₁, ?_⟩; rw [binaryFormPairing_apply]
      exact mul_neg_of_pos_of_neg (by omega) hr_neg

/-- The monomial support $S_{\mathrm{st}} = \{0, 2\}$ of the nondegenerate binary quadratic form
$X_0^2 + X_1^2$ ($d = 2$). -/
def stableQuadraticSupport : Finset ℕ := {0, 2}

/-- Unfolding lemma for `AlgebraicGeometry.stableQuadraticSupport`. -/
theorem stableQuadraticSupport_def : stableQuadraticSupport = {0, 2} := rfl

/-- Membership characterization for `AlgebraicGeometry.stableQuadraticSupport`:
$j \in \{0, 2\}$ iff $j = 0 \lor j = 2$. -/
@[simp, grind =]
theorem mem_stableQuadraticSupport_iff {j : ℕ} :
    j ∈ stableQuadraticSupport ↔ j = 0 ∨ j = 2 := by simp [stableQuadraticSupport]

/-- The support `AlgebraicGeometry.stableQuadraticSupport` is nonempty. -/
theorem stableQuadraticSupport_nonempty : stableQuadraticSupport.Nonempty := ⟨0, by simp⟩

/-- The binary quadratic form support $S_{\mathrm{st}} = \{0, 2\}$ is pairing-stable. -/
theorem isPairingStable_stableQuadraticSupport :
    IsPairingStable (binaryFormPairing 2) stableQuadraticSupport
      stableQuadraticSupport_nonempty := by
  rw [isPairingStable_binaryFormPairing_iff]
  exact ⟨⟨0, by simp, by decide⟩, ⟨2, by simp, by decide⟩⟩

/-- The binary quadratic form support $S_{\mathrm{st}} = \{0, 2\}$ is pairing-semistable. -/
theorem isPairingSemistable_stableQuadraticSupport :
    IsPairingSemistable (binaryFormPairing 2) stableQuadraticSupport
      stableQuadraticSupport_nonempty :=
  isPairingStable_stableQuadraticSupport.isPairingSemistable
    fun j _ ↦ binaryFormPairing_zero_right 2 j

/-- The stable binary quadratic support $S_{\mathrm{st}} = \{0, 2\}$ is not strictly
semistable. -/
theorem not_isPairingStrictlySemistable_stableQuadraticSupport :
    ¬ IsPairingStrictlySemistable (binaryFormPairing 2) stableQuadraticSupport
        stableQuadraticSupport_nonempty :=
  fun h ↦ h.2 isPairingStable_stableQuadraticSupport

/-- The stable binary quadratic support $S_{\mathrm{st}} = \{0, 2\}$ is not unstable. -/
theorem not_isPairingUnstable_stableQuadraticSupport :
    ¬ IsPairingUnstable (binaryFormPairing 2) stableQuadraticSupport
        stableQuadraticSupport_nonempty :=
  fun h ↦ h isPairingSemistable_stableQuadraticSupport

/-- The finitely supported state vector $e_0 + e_2 : \mathbb{N} \to_0 \mathbb{Z}$ representing the
nondegenerate binary quadratic form $X_0^2 + X_1^2$. -/
noncomputable def stableQuadraticState : ℕ →₀ ℤ := Finsupp.single 0 1 + Finsupp.single 2 1

/-- Unfolding lemma for `AlgebraicGeometry.stableQuadraticState`. -/
theorem stableQuadraticState_def :
    stableQuadraticState = Finsupp.single 0 1 + Finsupp.single 2 1 := rfl

/-- The active support of `AlgebraicGeometry.stableQuadraticState` is
`AlgebraicGeometry.stableQuadraticSupport`. -/
@[simp, grind =]
theorem stableQuadraticState_support :
    stableQuadraticState.support = stableQuadraticSupport := by
  ext j
  simp only [stableQuadraticState, Finsupp.mem_support_iff, add_apply,
    Finsupp.single_apply, mem_stableQuadraticSupport_iff]
  split_ifs <;> omega

/-- The active weight support of `AlgebraicGeometry.stableQuadraticState` is nonempty. -/
theorem stableQuadraticState_support_nonempty : stableQuadraticState.support.Nonempty := by
  rw [stableQuadraticState_support]; exact stableQuadraticSupport_nonempty

/-- For every nontrivial cocharacter parameter $r \ne 0$, the state vector
`AlgebraicGeometry.stableQuadraticState` has strictly negative Hilbert–Mumford minimal state
weight. -/
theorem mumfordMinStateWeight_stableQuadraticState_neg_of_ne_zero {r : ℤ} (hr : r ≠ 0) :
    mumfordMinStateWeight (binaryFormPairing 2) stableQuadraticState
      stableQuadraticState_support_nonempty r < 0 := by
  have hst : IsPairingStable (binaryFormPairing 2) stableQuadraticState.support
      stableQuadraticState_support_nonempty := by
    simpa only [stableQuadraticState_support] using isPairingStable_stableQuadraticSupport
  exact (isPairingStable_iff_forall_stateWeight (binaryFormPairing 2) stableQuadraticState
    stableQuadraticState_support_nonempty).mp hst r hr

/-- The monomial support $S_{\mathrm{sss}} = \{1\}$ of the hyperbolic binary quadratic monomial
$X_0 X_1$ ($d = 2$). -/
def strictlySemistableQuadraticSupport : Finset ℕ := {1}

/-- Unfolding lemma for `AlgebraicGeometry.strictlySemistableQuadraticSupport`. -/
theorem strictlySemistableQuadraticSupport_def : strictlySemistableQuadraticSupport = {1} := rfl

/-- Membership characterization for `AlgebraicGeometry.strictlySemistableQuadraticSupport`:
$j \in \{1\}$ iff $j = 1$. -/
@[simp, grind =]
theorem mem_strictlySemistableQuadraticSupport_iff {j : ℕ} :
    j ∈ strictlySemistableQuadraticSupport ↔ j = 1 := by simp [strictlySemistableQuadraticSupport]

/-- The support `AlgebraicGeometry.strictlySemistableQuadraticSupport` is nonempty. -/
theorem strictlySemistableQuadraticSupport_nonempty :
    strictlySemistableQuadraticSupport.Nonempty := ⟨1, by simp⟩

/-- The binary quadratic support $S_{\mathrm{sss}} = \{1\}$ is pairing-semistable. -/
theorem isPairingSemistable_strictlySemistableQuadraticSupport :
    IsPairingSemistable (binaryFormPairing 2) strictlySemistableQuadraticSupport
      strictlySemistableQuadraticSupport_nonempty := by
  rw [isPairingSemistable_binaryFormPairing_iff]
  exact ⟨⟨1, by simp, by decide⟩, ⟨1, by simp, by decide⟩⟩

/-- The binary quadratic support $S_{\mathrm{sss}} = \{1\}$ is not pairing-stable. -/
theorem not_isPairingStable_strictlySemistableQuadraticSupport :
    ¬ IsPairingStable (binaryFormPairing 2) strictlySemistableQuadraticSupport
        strictlySemistableQuadraticSupport_nonempty := by
  rw [isPairingStable_binaryFormPairing_iff]
  rintro ⟨⟨j, hj, hlt⟩, _⟩; rw [mem_strictlySemistableQuadraticSupport_iff] at hj; omega

/-- The binary quadratic support $S_{\mathrm{sss}} = \{1\}$ is strictly semistable. -/
theorem isPairingStrictlySemistable_strictlySemistableQuadraticSupport :
    IsPairingStrictlySemistable (binaryFormPairing 2) strictlySemistableQuadraticSupport
      strictlySemistableQuadraticSupport_nonempty :=
  ⟨isPairingSemistable_strictlySemistableQuadraticSupport,
    not_isPairingStable_strictlySemistableQuadraticSupport⟩

/-- The strictly semistable binary quadratic support $S_{\mathrm{sss}} = \{1\}$ is not unstable. -/
theorem not_isPairingUnstable_strictlySemistableQuadraticSupport :
    ¬ IsPairingUnstable (binaryFormPairing 2) strictlySemistableQuadraticSupport
        strictlySemistableQuadraticSupport_nonempty :=
  fun h ↦ h isPairingSemistable_strictlySemistableQuadraticSupport

/-- The monomial support $S_{\mathrm{un}} = \{0\}$ of the double-root binary quadratic form
$X_0^2$ ($d = 2$). -/
def unstableQuadraticSupport : Finset ℕ := {0}

/-- Unfolding lemma for `AlgebraicGeometry.unstableQuadraticSupport`. -/
theorem unstableQuadraticSupport_def : unstableQuadraticSupport = {0} := rfl

/-- Membership characterization for `AlgebraicGeometry.unstableQuadraticSupport`:
$j \in \{0\}$ iff $j = 0$. -/
@[simp, grind =]
theorem mem_unstableQuadraticSupport_iff {j : ℕ} :
    j ∈ unstableQuadraticSupport ↔ j = 0 := by simp [unstableQuadraticSupport]

/-- The support `AlgebraicGeometry.unstableQuadraticSupport` is nonempty. -/
theorem unstableQuadraticSupport_nonempty : unstableQuadraticSupport.Nonempty := ⟨0, by simp⟩

/-- The binary quadratic support $S_{\mathrm{un}} = \{0\}$ is not pairing-semistable. -/
theorem not_isPairingSemistable_unstableQuadraticSupport :
    ¬ IsPairingSemistable (binaryFormPairing 2) unstableQuadraticSupport
        unstableQuadraticSupport_nonempty := by
  rw [isPairingSemistable_binaryFormPairing_iff]
  rintro ⟨_, ⟨j, hj, hge⟩⟩; rw [mem_unstableQuadraticSupport_iff] at hj; omega

/-- The binary quadratic support $S_{\mathrm{un}} = \{0\}$ is not pairing-stable. -/
theorem not_isPairingStable_unstableQuadraticSupport :
    ¬ IsPairingStable (binaryFormPairing 2) unstableQuadraticSupport
        unstableQuadraticSupport_nonempty :=
  fun hst ↦ not_isPairingSemistable_unstableQuadraticSupport
    (hst.isPairingSemistable fun j _ ↦ binaryFormPairing_zero_right 2 j)

/-- The unstable binary quadratic support $S_{\mathrm{un}} = \{0\}$ is not strictly semistable. -/
theorem not_isPairingStrictlySemistable_unstableQuadraticSupport :
    ¬ IsPairingStrictlySemistable (binaryFormPairing 2) unstableQuadraticSupport
        unstableQuadraticSupport_nonempty :=
  fun h ↦ not_isPairingSemistable_unstableQuadraticSupport h.1

/-- The binary quadratic support $S_{\mathrm{un}} = \{0\}$ is pairing-unstable. -/
theorem isPairingUnstable_unstableQuadraticSupport :
    IsPairingUnstable (binaryFormPairing 2) unstableQuadraticSupport
      unstableQuadraticSupport_nonempty :=
  not_isPairingSemistable_unstableQuadraticSupport

end BinaryForms

end AlgebraicGeometry
