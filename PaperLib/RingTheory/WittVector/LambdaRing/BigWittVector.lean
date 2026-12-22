module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Big Witt Vectors, Ghost Coordinates, Newton Recurrence, and Verschiebung

This module develops the additive, ghost-coordinate, Newton-recurrence, and Verschiebung
calculus of Big Witt vectors $W(A) = 1 + t A[[t]]$ over an arbitrary commutative ring $A$ in
standard Lean axioms:

1. **Big Witt vectors, additive group, and Teichmüller lifts**: `PaperLib.BigWittVector A` models
   $W(A)$ as formal power series $P(t) = 1 + \sum_{n = 1}^\infty P_n t^n \in A[[t]]$, lifted to
   units `PaperLib.BigWittVector.toUnits`, with additive group
   `PaperLib.BigWittVector.instAddCommGroup`, Teichmüller lifts
   `PaperLib.BigWittVector.teichmuller` ($[a](t) = (1 - a t)^{-1}$), and pushforward
   `PaperLib.BigWittVector.mapAddHom`.
2. **Ghost coordinates, truncation, and Newton's recurrence**: `PaperLib.BigWittVector.ghostSeries`
   ($G_P(t) = t P'(t) P(t)^{-1}$) and `PaperLib.BigWittVector.ghostComponent` ($b_n : W(A) \to+ A$)
   obey $b_n([a]) = a^n$ ($n \ge 1$), functoriality under `mapAddHom`, truncation invariance, and
   Newton's identity $n P_n = \sum_{k = 0}^{n - 1} P_k b_{n - k}(P)$, yielding ghost injectivity
   (`PaperLib.BigWittVector.ext_of_ghostComponent`) over $\mathbb{N}$-torsion-free rings and
   rational reconstruction `PaperLib.BigWittVector.newtonCoeff` over commutative
   $\mathbb{Q}$-algebras.
3. **Verschiebung endomorphisms**: for $d \ge 1$, `PaperLib.BigWittVector.verschiebung` defines
   $V_d : W(A) \to+ W(A)$ sending $P(t) \mapsto P(t^d)$, satisfying
   $b_m(V_d(P)) = d \cdot b_{m / d}(P)$ if $d \mid m$ and $0$ otherwise, $V_1 = \mathrm{id}$,
   $V_d \circ V_e = V_{d e}$, and naturality with `mapAddHom`.

## Main declarations

- `PaperLib.BigWittVector`, `PaperLib.BigWittVector.coeff`, `PaperLib.BigWittVector.toUnits`,
  `PaperLib.BigWittVector.instAddCommGroup`, `PaperLib.BigWittVector.teichmuller`,
  `PaperLib.BigWittVector.mapAddHom`
- `PaperLib.BigWittVector.ghostSeries`, `PaperLib.BigWittVector.ghostComponent`,
  `PaperLib.BigWittVector.ghostAddHom`, `PaperLib.BigWittVector.natCast_mul_coeff_eq_sum_range`,
  `PaperLib.BigWittVector.natCast_mul_coeff_eq_ghostComponent_add_sum`,
  `PaperLib.BigWittVector.coeff_eq_of_ghostComponent_eq_le`,
  `PaperLib.BigWittVector.ext_of_ghostComponent`,
  `PaperLib.BigWittVector.instNoZeroSMulDivisorsNat`, `PaperLib.BigWittVector.newtonCoeff`,
  `PaperLib.BigWittVector.coeff_eq_newtonCoeff`, `PaperLib.BigWittVector.map_coeff_eq_newtonCoeff`,
  `PaperLib.BigWittVector.intCast_coeff_eq_newtonCoeff`
- `PaperLib.BigWittVector.verschiebung`, `PaperLib.BigWittVector.coeff_verschiebung`,
  `PaperLib.BigWittVector.ghostComponent_verschiebung`, `PaperLib.BigWittVector.verschiebung_one`,
  `PaperLib.BigWittVector.verschiebung_comp`, `PaperLib.BigWittVector.verschiebung_verschiebung`,
  `PaperLib.BigWittVector.mapAddHom_verschiebung`

## References

- A. W. M. Dress and C. Siebeneicher, *The Burnside ring of the infinite cyclic group and its
  relations to the necklace algebra, $\lambda$-rings, and the universal ring of Witt vectors*,
  Advances in Mathematics 78 (1989), no. 1, 1–41. DOI: `10.1016/0001-8708(89)90027-3`.
- N. Metropolis and G.-C. Rota, *Witt vectors and the algebra of necklaces*, Advances in
  Mathematics 50 (1983), no. 2, 95–125. DOI: `10.1016/0001-8708(83)90035-x`.
- D. Knutson, *$\lambda$-Rings and the Representation Theory of the Symmetric Group*, Lecture Notes
  in Mathematics 308, Springer-Verlag, 1973. DOI: `10.1007/bfb0069217`.
* Jonathan A. Huang, *A MacDonald formula for zeta functions of varieties over finite fields*,
  arXiv:1707.03479 (2017) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib

/-! ### 1. Big Witt Vectors and Additive Structure -/

/-- A Big Witt vector over a commutative ring $A$ (in the Bloch–Ramachandran power-series
convention) is a formal power series $P(t) = 1 + \sum_{n = 1}^\infty a_n t^n \in A[[t]]$ with
constant coefficient $1$. -/
@[ext]
structure BigWittVector (A : Type*) [CommRing A] where
  /-- Underlying formal power series $1 + \sum_{n = 1}^\infty a_n t^n \in A[[t]]$. -/
  series : PowerSeries A
  /-- Constant-term normalization $P(0) = 1$. -/
  constantCoeff_series : PowerSeries.constantCoeff series = 1 := by simp

attribute [simp, grind =] BigWittVector.constantCoeff_series

namespace BigWittVector

section Additive

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

/-- The $n$-th power-series coefficient $[t^n]P(t)$ of a Big Witt vector $P \in W(A)$. -/
noncomputable def coeff (n : ℕ) (P : BigWittVector A) : A := PowerSeries.coeff n P.series

/-- Definitional unfolding of `BigWittVector.coeff`. -/
theorem coeff_def (n : ℕ) (P : BigWittVector A) : P.coeff n = PowerSeries.coeff n P.series := (rfl)

/-- Degree-zero normalization $P_0 = 1$ for every $P \in W(A)$. -/
@[simp, grind =]
theorem coeff_zero (P : BigWittVector A) : P.coeff 0 = 1 := by
  rw [coeff_def, PowerSeries.coeff_zero_eq_constantCoeff_apply, P.constantCoeff_series]

/-- Extensionality of `BigWittVector A` via all power-series coefficients. -/
theorem ext_coeff {P Q : BigWittVector A} (h : ∀ n : ℕ, P.coeff n = Q.coeff n) : P = Q :=
  BigWittVector.ext (PowerSeries.ext h)

/-- Extensionality of `BigWittVector A` via positive-degree coefficients $n \ge 1$. -/
theorem ext_coeff_pos {P Q : BigWittVector A} (h : ∀ n : ℕ, 1 ≤ n → P.coeff n = Q.coeff n) :
    P = Q :=
  ext_coeff fun | 0 => by simp | m + 1 => h (m + 1) (Nat.succ_pos m)

/-- Every Big Witt vector $P \in W(A)$ defines an explicit unit in $A[[t]]^\times$. -/
noncomputable def toUnits (P : BigWittVector A) : (PowerSeries A)ˣ where
  val := P.series
  inv := PowerSeries.invOfUnit P.series 1
  val_inv := PowerSeries.mul_invOfUnit P.series 1 P.constantCoeff_series
  inv_val := PowerSeries.invOfUnit_mul P.series 1 P.constantCoeff_series

/-- Underlying formal power series of `BigWittVector.toUnits P` is `P.series`. -/
@[simp, grind =]
theorem val_toUnits (P : BigWittVector A) : (P.toUnits : PowerSeries A) = P.series := (rfl)

/-- Additive zero in $W(A)$ is the constant formal power series $1$. -/
noncomputable instance instZero : Zero (BigWittVector A) := ⟨⟨1, map_one _⟩⟩

/-- Underlying power series of $0 \in W(A)$ is $1 \in A[[t]]$. -/
@[simp, grind =] theorem series_zero : (0 : BigWittVector A).series = 1 := (rfl)

/-- Addition in $W(A)$ is multiplication of formal power series with constant term $1$. -/
noncomputable instance instAdd : Add (BigWittVector A) := ⟨fun P Q ↦ ⟨P.series * Q.series, by simp⟩⟩

/-- Underlying power series of $P + Q$ in $W(A)$ is $P(t) Q(t)$. -/
@[simp, grind =]
theorem series_add (P Q : BigWittVector A) : (P + Q).series = P.series * Q.series := (rfl)

/-- Additive negation in $W(A)$ is formal power-series inversion $P(t)^{-1}$. -/
noncomputable instance instNeg : Neg (BigWittVector A) :=
  ⟨fun P ↦ ⟨PowerSeries.invOfUnit P.series 1, by simp⟩⟩

/-- Underlying power series of $-P$ in $W(A)$ is `PowerSeries.invOfUnit P.series 1`. -/
theorem series_neg_def (P : BigWittVector A) : (-P).series = PowerSeries.invOfUnit P.series 1 :=
  (rfl)

/-- Right inverse identity $P(t) \cdot (-P)(t) = 1$ in $A[[t]]$. -/
@[simp, grind =]
theorem series_mul_neg (P : BigWittVector A) : P.series * (-P).series = 1 :=
  PowerSeries.mul_invOfUnit P.series 1 P.constantCoeff_series

/-- Left inverse identity $(-P)(t) \cdot P(t) = 1$ in $A[[t]]$. -/
@[simp, grind =]
theorem series_neg_mul (P : BigWittVector A) : (-P).series * P.series = 1 :=
  PowerSeries.invOfUnit_mul P.series 1 P.constantCoeff_series

/-- Uniqueness of the inverse series: if $P(t) g(t) = 1$, then $(-P)(t) = g(t)$. -/
theorem series_neg_eq_of_mul_eq_one {P : BigWittVector A} {g : PowerSeries A}
    (h : P.series * g = 1) : (-P).series = g := by
  calc (-P).series = (-P).series * (P.series * g) := by rw [h, mul_one]
    _ = ((-P).series * P.series) * g := (mul_assoc _ _ _).symm
    _ = g := by rw [series_neg_mul, one_mul]

/-- Subtraction in $W(A)$ is $P + (-Q)$. -/
noncomputable instance instSub : Sub (BigWittVector A) := ⟨fun P Q ↦ P + -Q⟩

/-- Commutative additive group structure on `BigWittVector A` via $(1 + t A[[t]], \cdot)$. -/
noncomputable instance instAddCommGroup : AddCommGroup (BigWittVector A) where
  add_assoc P Q R := BigWittVector.ext (mul_assoc P.series Q.series R.series)
  zero_add P := BigWittVector.ext (one_mul P.series)
  add_zero P := BigWittVector.ext (mul_one P.series)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel P := BigWittVector.ext (series_neg_mul P)
  sub_eq_add_neg _ _ := rfl
  add_comm P Q := BigWittVector.ext (mul_comm P.series Q.series)

/-- Positive-degree coefficients of $0 \in W(A)$ vanish. -/
@[simp, grind =]
theorem coeff_zero_right {n : ℕ} (hn : 1 ≤ n) : coeff n (0 : BigWittVector A) = 0 := by
  rw [coeff_def, series_zero, PowerSeries.coeff_one, ite_eq_right (by omega)]

/-- Cauchy convolution formula for `coeff n (P + Q)`. -/
@[simp, grind =]
theorem coeff_add (n : ℕ) (P Q : BigWittVector A) :
    coeff n (P + Q) = ∑ p ∈ Finset.antidiagonal n, coeff p.1 P * coeff p.2 Q :=
  PowerSeries.coeff_mul n P.series Q.series

/-- Degree-one coefficient is additive: $(P + Q)_1 = P_1 + Q_1$. -/
@[grind =]
theorem coeff_one_add (P Q : BigWittVector A) : coeff 1 (P + Q) = coeff 1 P + coeff 1 Q := by
  rw [coeff_add, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff i P * coeff j Q) 1, Finset.sum_range_succ, Finset.sum_range_one]
  simp [add_comm]

/-- Degree-one coefficient of $-P$ is $-P_1$. -/
@[simp, grind =]
theorem coeff_one_neg (P : BigWittVector A) : coeff 1 (-P) = -coeff 1 P := by
  have h := coeff_one_add P (-P)
  rw [add_neg_cancel, coeff_zero_right le_rfl] at h; exact eq_neg_of_add_eq_zero_right h.symm

/-- Underlying series of $n \bullet P$ ($n \in \mathbb{N}$) is $P(t)^n$. -/
theorem series_nsmul (n : ℕ) (P : BigWittVector A) : (n • P).series = P.series ^ n := by
  induction n with | zero => simp | succ m ih => rw [succ_nsmul, series_add, ih, pow_succ]

/-- Underlying unit of $P + Q$ is `P.toUnits * Q.toUnits`. -/
@[simp, grind =]
theorem toUnits_add (P Q : BigWittVector A) : (P + Q).toUnits = P.toUnits * Q.toUnits :=
  Units.ext rfl

/-- Underlying unit of $0 \in W(A)$ is $1$. -/
@[simp, grind =] theorem toUnits_zero : (0 : BigWittVector A).toUnits = 1 := Units.ext rfl

/-- Underlying unit of $-P$ is `P.toUnits⁻¹`. -/
@[simp, grind =] theorem toUnits_neg (P : BigWittVector A) : (-P).toUnits = P.toUnits⁻¹ :=
  Units.ext rfl

/-- Underlying series of $m \bullet P$ ($m \in \mathbb{Z}$) is `(P.toUnits ^ m).val`. -/
theorem series_zsmul (m : ℤ) (P : BigWittVector A) :
    (m • P).series = ((P.toUnits ^ m : (PowerSeries A)ˣ) : PowerSeries A) := by
  let φ : BigWittVector A →+ Additive (PowerSeries A)ˣ :=
    { toFun Q := Additive.ofMul Q.toUnits
      map_zero' := by simp [← ofMul_one]
      map_add' Q₁ Q₂ := by simp [← ofMul_mul] }
  simpa [φ, toMul_zsmul] using congrArg (Units.val ∘ Additive.toMul) (map_zsmul φ m P)

/-- Underlying series of finite sum $\sum_{i \in s} f(i)$ in $W(A)$ is $\prod_{i \in s} f(i)(t)$. -/
theorem series_sum {ι : Type*} (s : Finset ι) (f : ι → BigWittVector A) :
    (∑ i ∈ s, f i).series = ∏ i ∈ s, (f i).series := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, series_add, ih, Finset.prod_insert ha]

/-- The Teichmüller lift $[a] \in W(A)$ of $a \in A$, represented by the geometric series
$(1 - a t)^{-1} = \sum_{n = 0}^\infty a^n t^n \in A[[t]]$. -/
noncomputable def teichmuller (a : A) : BigWittVector A where
  series := PowerSeries.mk fun n ↦ a ^ n
  constantCoeff_series := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, pow_zero]

/-- Definitional unfolding of `(teichmuller a).series`. -/
theorem series_teichmuller (a : A) : (teichmuller a).series = PowerSeries.mk fun n ↦ a ^ n := (rfl)

/-- The $n$-th power-series coefficient of `[a]` is $a^n$. -/
@[simp, grind =]
theorem coeff_teichmuller (n : ℕ) (a : A) : coeff n (teichmuller a) = a ^ n := by
  rw [coeff_def, series_teichmuller, PowerSeries.coeff_mk]

/-- Fundamental geometric-series identity $([a])(t) \cdot (1 - a t) = 1$ in $A[[t]]$. -/
theorem series_teichmuller_mul_one_sub (a : A) :
    (teichmuller a).series * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  ext n; rcases n with _ | m
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_one,
      (teichmuller a).constantCoeff_series, map_sub, map_one, map_mul,
      PowerSeries.constantCoeff_X, mul_zero, sub_zero, mul_one]
  · rw [mul_sub, mul_one, map_sub, ← coeff_def, coeff_teichmuller,
      show (teichmuller a).series * (PowerSeries.C a * PowerSeries.X) =
        PowerSeries.X * (PowerSeries.C a * (teichmuller a).series) by ring,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, ← coeff_def, coeff_teichmuller,
      PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), pow_succ', sub_self]

/-- Commuted geometric-series identity $(1 - a t) \cdot ([a])(t) = 1$ in $A[[t]]$. -/
theorem one_sub_mul_series_teichmuller (a : A) :
    (1 - PowerSeries.C a * PowerSeries.X) * (teichmuller a).series = 1 := by
  rw [mul_comm, series_teichmuller_mul_one_sub]

/-- Underlying series of `-[a]` is the linear polynomial $1 - a t \in A[[t]]$. -/
@[simp, grind =]
theorem series_neg_teichmuller (a : A) :
    (-teichmuller a).series = 1 - PowerSeries.C a * PowerSeries.X :=
  series_neg_eq_of_mul_eq_one (series_teichmuller_mul_one_sub a)

/-- Teichmüller lift of $0 \in A$ is $0 \in W(A)$. -/
@[simp, grind =]
theorem teichmuller_zero : teichmuller (0 : A) = 0 :=
  ext_coeff_pos fun n hn ↦ by rw [coeff_teichmuller, coeff_zero_right hn, zero_pow (by omega)]

/-- Coefficientwise pushforward $W(f) : W(A) \to+ W(B)$ along $f : A \to+* B$. -/
noncomputable def mapAddHom (f : A →+* B) : BigWittVector A →+ BigWittVector B where
  toFun P := ⟨PowerSeries.map f P.series, by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, P.constantCoeff_series, map_one]⟩
  map_zero' := BigWittVector.ext (map_one (PowerSeries.map f))
  map_add' P Q := BigWittVector.ext (map_mul (PowerSeries.map f) P.series Q.series)

/-- Underlying formal power series of `mapAddHom f P` is `PowerSeries.map f P.series`. -/
@[simp, grind =]
theorem series_mapAddHom (f : A →+* B) (P : BigWittVector A) :
    (mapAddHom f P).series = PowerSeries.map f P.series := (rfl)

/-- Power-series coefficients of `mapAddHom f P` are $f(P_n)$. -/
@[simp, grind =]
theorem coeff_mapAddHom (f : A →+* B) (n : ℕ) (P : BigWittVector A) :
    coeff n (mapAddHom f P) = f (coeff n P) := PowerSeries.coeff_map f n P.series

/-- Pushforward `mapAddHom f` preserves Teichmüller elements: $W(f)([a]) = [f(a)]$. -/
@[simp, grind =]
theorem mapAddHom_teichmuller (f : A →+* B) (a : A) :
    mapAddHom f (teichmuller a) = teichmuller (f a) :=
  ext_coeff fun n ↦ by rw [coeff_mapAddHom, coeff_teichmuller, coeff_teichmuller, map_pow]

/-- Pushforward along the identity ring homomorphism is the identity on $W(A)$. -/
@[simp, grind =]
theorem mapAddHom_id (P : BigWittVector A) : mapAddHom (RingHom.id A) P = P :=
  ext_coeff fun n ↦ by simp

/-- Functoriality of `mapAddHom` under composition of ring homomorphisms. -/
theorem mapAddHom_mapAddHom (g : B →+* C) (f : A →+* B) (P : BigWittVector A) :
    mapAddHom g (mapAddHom f P) = mapAddHom (g.comp f) P :=
  ext_coeff fun n ↦ by
    rw [coeff_mapAddHom, coeff_mapAddHom, coeff_mapAddHom, RingHom.comp_apply]

end Additive

/-! ### 2. Ghost Coordinates and Newton's Lemma -/

section Ghost

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The logarithmic-derivative ghost generating series
$G_P(t) = t \bigl(\frac{d}{dt}P(t)\bigr) P(t)^{-1} = \sum_{n = 1}^\infty b_n(P) t^n \in A[[t]]$. -/
noncomputable def ghostSeries (P : BigWittVector A) : PowerSeries A :=
  PowerSeries.X * PowerSeries.derivative P.series * (-P).series

/-- Definitional unfolding of `BigWittVector.ghostSeries`. -/
theorem ghostSeries_def (P : BigWittVector A) :
    ghostSeries P = PowerSeries.X * PowerSeries.derivative P.series * (-P).series := (rfl)

/-- Fundamental logarithmic-derivative relation $P(t) G_P(t) = t \frac{d}{dt} P(t)$ in $A[[t]]$. -/
theorem series_mul_ghostSeries (P : BigWittVector A) :
    P.series * ghostSeries P = PowerSeries.X * PowerSeries.derivative P.series := by
  calc
    P.series * ghostSeries P =
        PowerSeries.X * PowerSeries.derivative P.series * (P.series * (-P).series) := by
      rw [ghostSeries_def]; ring
    _ = PowerSeries.X * PowerSeries.derivative P.series := by rw [series_mul_neg, mul_one]

/-- The $n$-th ghost component $b_n(P) = [t^n] G_P(t)$ of $P \in W(A)$. -/
noncomputable def ghostComponent (n : ℕ) (P : BigWittVector A) : A :=
  PowerSeries.coeff n (ghostSeries P)

/-- Definitional unfolding of `BigWittVector.ghostComponent`. -/
theorem ghostComponent_def (n : ℕ) (P : BigWittVector A) :
    ghostComponent n P = PowerSeries.coeff n (ghostSeries P) := (rfl)

/-- Coefficient extraction from `ghostSeries P` gives `ghostComponent n P`. -/
@[simp, grind =]
theorem coeff_ghostSeries (n : ℕ) (P : BigWittVector A) :
    PowerSeries.coeff n (ghostSeries P) = ghostComponent n P := (rfl)

/-- Degree-zero ghost component vanishes: $b_0(P) = 0$. -/
@[simp, grind =]
theorem ghostComponent_zero (P : BigWittVector A) : ghostComponent 0 P = 0 := by
  rw [ghostComponent_def, ghostSeries_def, mul_assoc, PowerSeries.coeff_zero_X_mul]

/-- Additivity $G_{P + Q}(t) = G_P(t) + G_Q(t)$ of the ghost series via Leibniz's rule. -/
@[simp, grind =]
theorem ghostSeries_add (P Q : BigWittVector A) :
    ghostSeries (P + Q) = ghostSeries P + ghostSeries Q := by
  have hneg : (-(P + Q)).series = (-P).series * (-Q).series := by rw [neg_add, series_add]
  rw [ghostSeries_def, ghostSeries_def, ghostSeries_def, series_add, hneg,
    PowerSeries.derivative.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination
    (PowerSeries.X * PowerSeries.derivative P.series * (-P).series) * series_mul_neg Q +
    (PowerSeries.X * PowerSeries.derivative Q.series * (-Q).series) * series_mul_neg P

/-- Ghost series of $0 \in W(A)$ vanishes. -/
@[simp, grind =]
theorem ghostSeries_zero : ghostSeries (0 : BigWittVector A) = 0 := by
  have h := ghostSeries_add (0 : BigWittVector A) 0
  rw [zero_add] at h; exact add_eq_left.mp h.symm

/-- Ghost series of $-P$ is $-G_P(t)$. -/
@[simp, grind =]
theorem ghostSeries_neg (P : BigWittVector A) : ghostSeries (-P) = -ghostSeries P :=
  eq_neg_of_add_eq_zero_left (by rw [← ghostSeries_add, neg_add_cancel, ghostSeries_zero])

/-- The $n$-th ghost component bundled as an additive homomorphism $W(A) \to+ A$. -/
noncomputable def ghostAddHom (n : ℕ) : BigWittVector A →+ A where
  toFun := ghostComponent n
  map_zero' := by rw [ghostComponent_def, ghostSeries_zero, map_zero]
  map_add' P Q := by rw [ghostComponent_def, ghostSeries_add, map_add]; rfl

/-- Evaluation of `BigWittVector.ghostAddHom n` at `P`. -/
@[simp, grind =]
theorem ghostAddHom_apply (n : ℕ) (P : BigWittVector A) : ghostAddHom n P = ghostComponent n P :=
  (rfl)

/-- Additivity $b_n(P + Q) = b_n(P) + b_n(Q)$ of ghost components. -/
@[simp, grind =]
theorem ghostComponent_add (n : ℕ) (P Q : BigWittVector A) :
    ghostComponent n (P + Q) = ghostComponent n P + ghostComponent n Q :=
  (ghostAddHom n).map_add P Q

/-- Vanishing $b_n(0) = 0$ of ghost components at $0 \in W(A)$. -/
@[simp, grind =]
theorem ghostComponent_zero_right (n : ℕ) : ghostComponent n (0 : BigWittVector A) = 0 :=
  (ghostAddHom n).map_zero

/-- Negation law $b_n(-P) = -b_n(P)$ for ghost components. -/
@[simp, grind =]
theorem ghostComponent_neg (n : ℕ) (P : BigWittVector A) :
    ghostComponent n (-P) = -ghostComponent n P := (ghostAddHom n).map_neg P

/-- Subtraction law $b_n(P - Q) = b_n(P) - b_n(Q)$ for ghost components. -/
theorem ghostComponent_sub (n : ℕ) (P Q : BigWittVector A) :
    ghostComponent n (P - Q) = ghostComponent n P - ghostComponent n Q :=
  (ghostAddHom n).map_sub P Q

/-- Finite-sum additivity of ghost components. -/
theorem ghostComponent_sum {ι : Type*} (s : Finset ι) (f : ι → BigWittVector A) (n : ℕ) :
    ghostComponent n (∑ i ∈ s, f i) = ∑ i ∈ s, ghostComponent n (f i) := map_sum (ghostAddHom n) f s

/-- $\mathbb{N}$-scalar linearity of ghost components. -/
theorem ghostComponent_nsmul (n m : ℕ) (P : BigWittVector A) :
    ghostComponent n (m • P) = m • ghostComponent n P := map_nsmul (ghostAddHom n) m P

/-- On a Teichmüller element $[a]$, the $n$-th ghost component ($n \ge 1$) equals $a^n$. -/
@[simp, grind =]
theorem ghostComponent_teichmuller (a : A) {n : ℕ} (hn : 1 ≤ n) :
    ghostComponent n (teichmuller a) = a ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hd : PowerSeries.derivative (PowerSeries.C a * PowerSeries.X) = PowerSeries.C a := by
    rw [PowerSeries.derivative.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_X]; simp
  have hneg : ghostSeries (-teichmuller a) =
      -(PowerSeries.X * (PowerSeries.C a * (teichmuller a).series)) := by
    rw [ghostSeries_def, neg_neg, series_neg_teichmuller, map_sub, PowerSeries.derivative_one,
      zero_sub, hd]; ring
  have hgs : ghostSeries (teichmuller a) =
      PowerSeries.X * (PowerSeries.C a * (teichmuller a).series) := by
    rw [← neg_inj, ← ghostSeries_neg, hneg]
  rw [ghostComponent_def, hgs, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
    ← coeff_def, coeff_teichmuller, pow_succ']

/-- Newton's identity in `Finset.range` form: for $n \ge 1$,
$n \cdot P_n = \sum_{k = 0}^{n - 1} P_k \, b_{n - k}(P)$. -/
theorem natCast_mul_coeff_eq_sum_range {n : ℕ} (hn : 1 ≤ n) (P : BigWittVector A) :
    (n : A) * coeff n P = ∑ k ∈ Finset.range n, coeff k P * ghostComponent (n - k) P := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := congrArg (PowerSeries.coeff (m + 1)) (series_mul_ghostSeries P)
  have hrhs : PowerSeries.coeff (m + 1) (PowerSeries.X * PowerSeries.derivative P.series) =
      ((m + 1 : ℕ) : A) * coeff (m + 1) P := by
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_def,
      Nat.cast_add, Nat.cast_one]; ring
  rw [hrhs, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ PowerSeries.coeff k P.series * PowerSeries.coeff l (ghostSeries P)) (m + 1),
    Finset.sum_range_succ] at h
  simp only [Nat.sub_self, coeff_ghostSeries, ghostComponent_zero, mul_zero, add_zero] at h
  exact h.symm.trans (Finset.sum_congr rfl fun _ _ ↦ rfl)

/-- Newton's identity isolating the leading ghost term: for $n \ge 1$,
$n \cdot P_n = b_n(P) + \sum_{k = 1}^{n - 1} P_k \, b_{n - k}(P)$. -/
theorem natCast_mul_coeff_eq_ghostComponent_add_sum {n : ℕ} (hn : 1 ≤ n) (P : BigWittVector A) :
    (n : A) * coeff n P =
      ghostComponent n P + ∑ k ∈ Finset.Ico 1 n, coeff k P * ghostComponent (n - k) P := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [natCast_mul_coeff_eq_sum_range (Nat.succ_pos m), Finset.sum_range_succ']
  simp only [Nat.sub_zero, coeff_zero, one_mul, add_comm]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega),
      by have := Finset.mem_Ico.mp hj; omega⟩) (fun _ _ ↦ rfl)

/-- First ghost component equals the degree-one power-series coefficient: $b_1(P) = P_1$. -/
@[simp, grind =]
theorem ghostComponent_one (P : BigWittVector A) : ghostComponent 1 P = coeff 1 P := by
  simpa using (natCast_mul_coeff_eq_ghostComponent_add_sum (n := 1) le_rfl P).symm

/-- Ghost components commute with ring-homomorphism pushforward `mapAddHom f`. -/
@[simp, grind =]
theorem ghostComponent_mapAddHom (f : A →+* B) (n : ℕ) (P : BigWittVector A) :
    ghostComponent n (mapAddHom f P) = f (ghostComponent n P) := by
  have hneg : (-mapAddHom f P).series = PowerSeries.map f (-P).series :=
    series_neg_eq_of_mul_eq_one <| by rw [series_mapAddHom, ← map_mul, series_mul_neg, map_one]
  have hder : PowerSeries.derivative (PowerSeries.map f P.series) =
      PowerSeries.map f (PowerSeries.derivative P.series) := by
    ext k; simp [PowerSeries.coeff_map, PowerSeries.coeff_derivative]
  have hgs : ghostSeries (mapAddHom f P) = PowerSeries.map f (ghostSeries P) := by
    rw [ghostSeries_def, ghostSeries_def, series_mapAddHom, hneg, hder, map_mul, map_mul,
      PowerSeries.map_X]
  rw [ghostComponent_def, hgs, PowerSeries.coeff_map, coeff_ghostSeries]

/-- Truncation lemma: if `P` and `Q` agree on `coeff k` for all $k \le N$, then `-P` and `-Q`
agree on `coeff k` for all $k \le N$. -/
theorem coeff_neg_eq_of_coeff_eq_le {N : ℕ} {P Q : BigWittVector A}
    (h : ∀ k ≤ N, coeff k P = coeff k Q) : ∀ k ≤ N, coeff k (-P) = coeff k (-Q) := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | m
    · simp
    · have hP := congrArg (PowerSeries.coeff (m + 1)) (series_mul_neg P)
      have hQ := congrArg (PowerSeries.coeff (m + 1)) (series_mul_neg Q)
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ PowerSeries.coeff i P.series * PowerSeries.coeff j (-P).series) (m + 1),
        Finset.sum_range_succ'] at hP
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ PowerSeries.coeff i Q.series * PowerSeries.coeff j (-Q).series) (m + 1),
        Finset.sum_range_succ'] at hQ
      simp only [Nat.sub_zero, ← coeff_def, coeff_zero, one_mul] at hP hQ
      have hsum :
          ∑ i ∈ Finset.range (m + 1), coeff (i + 1) P * coeff (m + 1 - (i + 1)) (-P) =
          ∑ i ∈ Finset.range (m + 1), coeff (i + 1) Q * coeff (m + 1 - (i + 1)) (-Q) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hilt := Finset.mem_range.mp hi
          rw [h (i + 1) (by omega), ih (m + 1 - (i + 1)) (by omega) (by omega)]
      linear_combination hP - hQ - hsum

/-- Truncation lemma: if `P` and `Q` agree on `coeff k` for all $k \le N$, then they agree on
`ghostComponent r` for all $r \le N$. -/
theorem ghostComponent_eq_of_coeff_eq_le {N : ℕ} {P Q : BigWittVector A}
    (h : ∀ k ≤ N, coeff k P = coeff k Q) : ∀ r ≤ N, ghostComponent r P = ghostComponent r Q := by
  have hneg := coeff_neg_eq_of_coeff_eq_le h
  intro r hr
  rcases r with _ | m
  · simp
  · rw [ghostComponent_def, ghostComponent_def, ghostSeries_def, ghostSeries_def,
      mul_assoc, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_eq := Finset.mem_antidiagonal.mp hp
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, ← coeff_def, ← coeff_def,
      ← coeff_def, ← coeff_def, h (p.1 + 1) (by omega), hneg p.2 (by omega)]

/-- Bounded torsion-free injectivity: over a ring $A$ with `NoZeroSMulDivisors ℕ A`, equality of
ghost components $b_r(P) = b_r(Q)$ for $1 \le r \le N$ implies $P_n = Q_n$ for all $n \le N$. -/
theorem coeff_eq_of_ghostComponent_eq_le [NoZeroSMulDivisors ℕ A] {N : ℕ} {P Q : BigWittVector A}
    (h : ∀ r, 1 ≤ r → r ≤ N → ghostComponent r P = ghostComponent r Q) :
    ∀ n ≤ N, coeff n P = coeff n Q := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · simp
    · have hP := natCast_mul_coeff_eq_sum_range (Nat.succ_pos m) P
      have hQ := natCast_mul_coeff_eq_sum_range (Nat.succ_pos m) Q
      have hsum :
          ∑ k ∈ Finset.range (m + 1), coeff k P * ghostComponent (m + 1 - k) P =
          ∑ k ∈ Finset.range (m + 1), coeff k Q * ghostComponent (m + 1 - k) Q :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hklt := Finset.mem_range.mp hk
          rw [ih k hklt (by omega), h (m + 1 - k) (by omega) (by omega)]
      have hsmul : (m + 1) • (coeff (m + 1) P - coeff (m + 1) Q) = 0 := by
        rw [nsmul_eq_mul, mul_sub, sub_eq_zero, hP, hsum, ← hQ]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left (Nat.succ_ne_zero m))

/-- Torsion-free ghost injectivity: over a commutative ring $A$ with `NoZeroSMulDivisors ℕ A`,
two Big Witt vectors with the same positive-index ghost components are equal. -/
theorem ext_of_ghostComponent [NoZeroSMulDivisors ℕ A] {P Q : BigWittVector A}
    (h : ∀ n, 1 ≤ n → ghostComponent n P = ghostComponent n Q) : P = Q :=
  ext_coeff fun n ↦ coeff_eq_of_ghostComponent_eq_le (fun r hr _ ↦ h r hr) n le_rfl

/-- If $A$ has no $\mathbb{N}$-torsion, then neither does `BigWittVector A`. -/
instance instNoZeroSMulDivisorsNat [NoZeroSMulDivisors ℕ A] :
    NoZeroSMulDivisors ℕ (BigWittVector A) where
  eq_zero_or_eq_zero_of_smul_eq_zero {m P} hmP := by
    rcases eq_or_ne m 0 with rfl | hm
    · exact Or.inl rfl
    · refine Or.inr (ext_of_ghostComponent fun n _ ↦ ?_)
      have hg := congrArg (ghostComponent n) hmP
      rw [ghostComponent_nsmul, ghostComponent_zero_right] at hg
      rw [ghostComponent_zero_right]
      exact (smul_eq_zero.mp hg).resolve_left hm

/-- Explicit rational Newton recurrence reconstructing power-series coefficients from ghost
coordinates $b_1, \dots, b_n$ over any commutative $\mathbb{Q}$-algebra $A$:
`newtonCoeff 0 b = 1` and
`newtonCoeff n b = (n : ℚ)⁻¹ • (b n + ∑ k ∈ Ico 1 n, newtonCoeff k b * b (n - k))` for $n \ge 1$. -/
noncomputable def newtonCoeff [Algebra ℚ A] : ℕ → (ℕ → A) → A
  | 0, _ => 1
  | m + 1, b =>
    ((m + 1 : ℕ) : ℚ)⁻¹ • (b (m + 1) +
      ∑ k ∈ (Finset.Ico 1 (m + 1)).attach, newtonCoeff k.val b * b (m + 1 - k.val))
termination_by n _ => n
decreasing_by exact (Finset.mem_Ico.mp k.property).2

/-- Degree-zero normalization `newtonCoeff 0 b = 1`. -/
@[simp, grind =] theorem newtonCoeff_zero [Algebra ℚ A] (b : ℕ → A) : newtonCoeff 0 b = 1 := by
  rw [newtonCoeff]

/-- Successor formula for `BigWittVector.newtonCoeff`. -/
theorem newtonCoeff_succ [Algebra ℚ A] (m : ℕ) (b : ℕ → A) :
    newtonCoeff (m + 1) b = ((m + 1 : ℕ) : ℚ)⁻¹ •
      (b (m + 1) + ∑ k ∈ Finset.Ico 1 (m + 1), newtonCoeff k b * b (m + 1 - k)) := by
  rw [newtonCoeff, Finset.sum_attach (Finset.Ico 1 (m + 1))
    (fun k ↦ newtonCoeff k b * b (m + 1 - k))]

/-- Positive-index formula for `BigWittVector.newtonCoeff` ($n \ge 1$). -/
theorem newtonCoeff_pos [Algebra ℚ A] {n : ℕ} (hn : 1 ≤ n) (b : ℕ → A) :
    newtonCoeff n b = (n : ℚ)⁻¹ • (b n + ∑ k ∈ Finset.Ico 1 n, newtonCoeff k b * b (n - k)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; exact newtonCoeff_succ m b

/-- `newtonCoeff n b` depends only on $b_1, \dots, b_n$. -/
theorem newtonCoeff_congr [Algebra ℚ A] {n : ℕ} {b₁ b₂ : ℕ → A}
    (h : ∀ k, 1 ≤ k → k ≤ n → b₁ k = b₂ k) : newtonCoeff n b₁ = newtonCoeff n b₂ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · simp
    · rw [newtonCoeff_succ, newtonCoeff_succ, h (m + 1) (Nat.succ_pos m) le_rfl]
      congr 2; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_mem := Finset.mem_Ico.mp hk
      rw [ih k hk_mem.2 (fun j hj1 hjk ↦ h j hj1 (by omega)), h (m + 1 - k) (by omega) (by omega)]

/-- Over any commutative $\mathbb{Q}$-algebra $A$, Newton's polynomial recurrence reconstructs
every coefficient $P_n$ from $b_1(P), \dots, b_n(P)$. -/
theorem coeff_eq_newtonCoeff [Algebra ℚ A] (P : BigWittVector A) (n : ℕ) :
    coeff n P = newtonCoeff n (fun k ↦ ghostComponent k P) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · simp
    · rw [newtonCoeff_succ]
      have hnewt := natCast_mul_coeff_eq_ghostComponent_add_sum (Nat.succ_pos m) P
      have hsum :
          ∑ k ∈ Finset.Ico 1 (m + 1),
            newtonCoeff k (fun j ↦ ghostComponent j P) * ghostComponent (m + 1 - k) P =
          ∑ k ∈ Finset.Ico 1 (m + 1), coeff k P * ghostComponent (m + 1 - k) P :=
        Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_Ico.mp hk).2]
      rw [hsum, ← hnewt]
      have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hcast : ((m + 1 : ℕ) : A) * coeff (m + 1) P =
          ((m + 1 : ℕ) : ℚ) • coeff (m + 1) P := by rw [Algebra.smul_def, map_natCast]
      rw [hcast, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Rational reconstruction of $P_n$ along any ring homomorphism $f : A \to+* B$ into a
$\mathbb{Q}$-algebra $B$. -/
theorem map_coeff_eq_newtonCoeff [Algebra ℚ B] (f : A →+* B) (P : BigWittVector A) (n : ℕ) :
    f (coeff n P) = newtonCoeff n (fun k ↦ f (ghostComponent k P)) := by
  rw [← coeff_mapAddHom, coeff_eq_newtonCoeff]
  exact newtonCoeff_congr fun k _ _ ↦ ghostComponent_mapAddHom f k P

/-- Over $\mathbb{Z}$, casting `coeff n P` to $\mathbb{Q}$ equals `newtonCoeff n` evaluated on the
rational casts of $b_1(P), \dots, b_n(P)$. -/
theorem intCast_coeff_eq_newtonCoeff (P : BigWittVector ℤ) (n : ℕ) :
    ((coeff n P : ℤ) : ℚ) = newtonCoeff n (fun k ↦ ((ghostComponent k P : ℤ) : ℚ)) :=
  map_coeff_eq_newtonCoeff (Int.castRingHom ℚ) P n

end Ghost

/-! ### 3. Verschiebung Operators -/

section Verschiebung

variable {A B : Type*} [CommRing A] [CommRing B]

private lemma sum_antidiagonal_dvd {R : Type*} [NonUnitalNonAssocSemiring R]
    {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (f g : ℕ → R) :
    ∑ p ∈ Finset.antidiagonal (d * k),
      (if d ∣ p.1 then f (p.1 / d) else 0) * (if d ∣ p.2 then g (p.2 / d) else 0) =
    ∑ q ∈ Finset.antidiagonal k, f q.1 * g q.2 := by
  classical
  have hinj : Set.InjOn (fun q : ℕ × ℕ ↦ (d * q.1, d * q.2)) (Finset.antidiagonal k) :=
    fun _ _ _ _ h ↦ Prod.ext
      (Nat.eq_of_mul_eq_mul_left hd (Prod.mk.inj h).1)
      (Nat.eq_of_mul_eq_mul_left hd (Prod.mk.inj h).2)
  have hsub : (Finset.antidiagonal k).image (fun q : ℕ × ℕ ↦ (d * q.1, d * q.2)) ⊆
      Finset.antidiagonal (d * k) := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    exact Finset.mem_antidiagonal.mpr (by rw [← mul_add, Finset.mem_antidiagonal.mp hq])
  rw [← Finset.sum_subset hsub, Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [ite_eq_left (dvd_mul_right d q.1), ite_eq_left (dvd_mul_right d q.2),
      Nat.mul_div_cancel_left q.1 hd, Nat.mul_div_cancel_left q.2 hd]
  · intro p hp hp_not
    by_cases h1 : d ∣ p.1
    · by_cases h2 : d ∣ p.2
      · exfalso
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := And.intro h1 h2
        have hab : a + b = k := Nat.eq_of_mul_eq_mul_left hd <| by
          rw [mul_add, ← ha, ← hb, Finset.mem_antidiagonal.mp hp]
        exact hp_not (Finset.mem_image.mpr
          ⟨(a, b), Finset.mem_antidiagonal.mpr hab, Prod.ext ha.symm hb.symm⟩)
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

private lemma sum_antidiagonal_not_dvd {R : Type*} [NonUnitalNonAssocSemiring R]
    {d m : ℕ} (hdm : ¬ d ∣ m) (f g : ℕ → R) :
    ∑ p ∈ Finset.antidiagonal m,
      (if d ∣ p.1 then f (p.1 / d) else 0) * (if d ∣ p.2 then g (p.2 / d) else 0) = 0 := by
  classical
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  by_cases h1 : d ∣ p.1
  · have h2 : ¬ d ∣ p.2 := fun h2 ↦ hdm (Finset.mem_antidiagonal.mp hp ▸ dvd_add h1 h2)
    rw [ite_eq_right h2, mul_zero]
  · rw [ite_eq_right h1, zero_mul]

private noncomputable def verschiebungFun (d : ℕ) (P : BigWittVector A) : BigWittVector A where
  series := PowerSeries.mk fun m ↦ if d ∣ m then coeff (m / d) P else 0
  constantCoeff_series := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      ite_eq_left (dvd_zero d), Nat.zero_div, coeff_zero]

private lemma coeff_verschiebungFun (d m : ℕ) (P : BigWittVector A) :
    coeff m (verschiebungFun d P) = if d ∣ m then coeff (m / d) P else 0 := by
  rw [coeff_def, verschiebungFun, PowerSeries.coeff_mk]

/-- The $d$-th Big Witt Verschiebung additive endomorphism $V_d : W(A) \to+ W(A)$ ($d \ge 1$),
sending $P(t) = 1 + \sum_{n \ge 1} a_n t^n$ to $P(t^d) = 1 + \sum_{n \ge 1} a_n t^{n d}$. -/
noncomputable def verschiebung (d : ℕ) (hd : 1 ≤ d) : BigWittVector A →+ BigWittVector A where
  toFun := verschiebungFun d
  map_zero' := ext_coeff_pos fun m hm ↦ by
    rw [coeff_verschiebungFun, coeff_zero_right hm]
    split_ifs with hdm
    · obtain ⟨k, rfl⟩ := hdm
      have hk : 1 ≤ k := by rcases eq_or_ne k 0 with rfl | _ <;> omega
      rw [Nat.mul_div_cancel_left k hd, coeff_zero_right hk]
    · rfl
  map_add' P Q := ext_coeff fun m ↦ by
    rw [coeff_verschiebungFun, coeff_add, coeff_add]
    simp_rw [coeff_verschiebungFun]
    by_cases hdm : d ∣ m
    · obtain ⟨k, rfl⟩ := hdm
      rw [ite_eq_left (dvd_mul_right d k), Nat.mul_div_cancel_left k hd,
        sum_antidiagonal_dvd hd k (fun i ↦ coeff i P) (fun j ↦ coeff j Q)]
    · rw [ite_eq_right hdm,
        sum_antidiagonal_not_dvd hdm (fun i ↦ coeff i P) (fun j ↦ coeff j Q)]

/-- Underlying formal power series of `verschiebung d hd P`. -/
theorem series_verschiebung (d : ℕ) (hd : 1 ≤ d) (P : BigWittVector A) :
    (verschiebung d hd P).series = PowerSeries.mk fun m ↦ if d ∣ m then coeff (m / d) P else 0 :=
  (rfl)

/-- Power-series coefficients of `verschiebung d hd P`: $(V_d(P))_m = P_{m / d}$ when $d \mid m$
and $0$ otherwise. -/
@[simp, grind =]
theorem coeff_verschiebung (d : ℕ) (hd : 1 ≤ d) (m : ℕ) (P : BigWittVector A) :
    coeff m (verschiebung d hd P) = if d ∣ m then coeff (m / d) P else 0 :=
  coeff_verschiebungFun d m P

/-- Ghost components of `verschiebung d hd P`: for every $m \in \mathbb{N}$,
$b_m(V_d(P)) = d \cdot b_{m / d}(P)$ if $d \mid m$ and $0$ otherwise. -/
@[simp, grind =]
theorem ghostComponent_verschiebung (d : ℕ) (hd : 1 ≤ d) (m : ℕ) (P : BigWittVector A) :
    ghostComponent m (verschiebung d hd P) =
      if d ∣ m then d • ghostComponent (m / d) P else 0 := by
  let V := verschiebung d hd P
  let H : PowerSeries A :=
    PowerSeries.mk fun n ↦ if d ∣ n then d • ghostComponent (n / d) P else 0
  have hVH : V.series * H = PowerSeries.X * PowerSeries.derivative V.series := by
    ext n; rcases n with _ | n
    · rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        V.constantCoeff_series, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_mk, ite_eq_left (dvd_zero d), Nat.zero_div, ghostComponent_zero,
        smul_zero]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, ← coeff_def,
        coeff_verschiebung, PowerSeries.coeff_mul]
      have hterm : ∀ p ∈ Finset.antidiagonal (n + 1),
          PowerSeries.coeff p.1 V.series * PowerSeries.coeff p.2 H =
          (if d ∣ p.1 then coeff (p.1 / d) P else 0) *
            (if d ∣ p.2 then d • ghostComponent (p.2 / d) P else 0) := fun p _ ↦ by
        rw [← coeff_def, coeff_verschiebung, PowerSeries.coeff_mk]
      rw [Finset.sum_congr rfl hterm]
      by_cases hdm : d ∣ n + 1
      · obtain ⟨k, hk⟩ := hdm
        obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by
          rcases eq_or_ne k 0 with rfl | _ <;> omega⟩
        rw [hk, ite_eq_left (dvd_mul_right d (r + 1)), Nat.mul_div_cancel_left (r + 1) hd,
          sum_antidiagonal_dvd hd (r + 1) (fun i ↦ coeff i P) (fun j ↦ d • ghostComponent j P)]
        have hP := congrArg (PowerSeries.coeff (r + 1)) (series_mul_ghostSeries P)
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_derivative, ← coeff_def] at hP
        have hsum :
            ∑ q ∈ Finset.antidiagonal (r + 1), coeff q.1 P * (d • ghostComponent q.2 P) =
            (d : A) * ∑ q ∈ Finset.antidiagonal (r + 1),
              PowerSeries.coeff q.1 P.series * PowerSeries.coeff q.2 (ghostSeries P) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [nsmul_eq_mul, coeff_def, coeff_ghostSeries]; ring
        have hcast : ((n + 1 : ℕ) : A) = (d : A) * ((r : A) + 1) := by
          rw [hk, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        rw [hsum, hP, show (n : A) + 1 = ((n + 1 : ℕ) : A) by push_cast; rfl, hcast]; ring
      · rw [ite_eq_right hdm, zero_mul,
          sum_antidiagonal_not_dvd hdm (fun i ↦ coeff i P) (fun j ↦ d • ghostComponent j P)]
  have hgs : ghostSeries V = H := by
    rw [ghostSeries_def, ← hVH, mul_right_comm, series_mul_neg, one_mul]
  change PowerSeries.coeff m (ghostSeries V) = _
  rw [hgs, PowerSeries.coeff_mk]

/-- First Verschiebung operator $V_1 : W(A) \to+ W(A)$ is the identity. -/
@[simp, grind =]
theorem verschiebung_one : verschiebung (A := A) 1 le_rfl = AddMonoidHom.id (BigWittVector A) :=
  AddMonoidHom.ext fun P ↦ ext_coeff fun m ↦ by
    rw [coeff_verschiebung, ite_eq_left (one_dvd m), Nat.div_one, AddMonoidHom.id_apply]

/-- Iterated Verschiebung identity $V_d(V_e(P)) = V_{d e}(P)$ for $d, e \ge 1$. -/
@[simp, grind =]
theorem verschiebung_verschiebung (d : ℕ) (hd : 1 ≤ d) (e : ℕ) (he : 1 ≤ e)
    (P : BigWittVector A) :
    verschiebung d hd (verschiebung e he P) = verschiebung (d * e) (Nat.mul_pos hd he) P := by
  refine ext_coeff fun m ↦ ?_
  rw [coeff_verschiebung, coeff_verschiebung, coeff_verschiebung]
  by_cases hde : d * e ∣ m
  · obtain ⟨k, rfl⟩ := hde
    have hd_dvd : d ∣ d * e * k := ⟨e * k, by ring⟩
    have he_dvd : e ∣ (d * e * k) / d := by
      rw [mul_assoc, Nat.mul_div_cancel_left (e * k) hd]; exact dvd_mul_right e k
    rw [ite_eq_left hd_dvd, ite_eq_left he_dvd, ite_eq_left (dvd_mul_right (d * e) k),
      Nat.div_div_eq_div_mul]
  · rw [ite_eq_right hde]
    by_cases hd_dvd : d ∣ m
    · have he_ndvd : ¬ e ∣ m / d := fun he_dvd ↦ by
        obtain ⟨q, rfl⟩ := hd_dvd
        rw [Nat.mul_div_cancel_left q hd] at he_dvd
        obtain ⟨r, rfl⟩ := he_dvd; exact hde ⟨r, by ring⟩
      rw [ite_eq_left hd_dvd, ite_eq_right he_ndvd]
    · rw [ite_eq_right hd_dvd]

/-- Composition law $V_d \circ V_e = V_{d e}$ for Verschiebung endomorphisms ($d, e \ge 1$). -/
theorem verschiebung_comp (d : ℕ) (hd : 1 ≤ d) (e : ℕ) (he : 1 ≤ e) :
    (verschiebung (A := A) d hd).comp (verschiebung e he) =
      verschiebung (d * e) (Nat.mul_pos hd he) :=
  AddMonoidHom.ext fun P ↦ verschiebung_verschiebung d hd e he P

/-- Pushforward along a ring homomorphism $f : A \to+* B$ commutes with Verschiebung:
$W(f)(V_d(P)) = V_d(W(f)(P))$. -/
@[simp, grind =]
theorem mapAddHom_verschiebung (f : A →+* B) (d : ℕ) (hd : 1 ≤ d) (P : BigWittVector A) :
    mapAddHom f (verschiebung d hd P) = verschiebung d hd (mapAddHom f P) := by
  refine ext_coeff fun m ↦ ?_
  rw [coeff_mapAddHom, coeff_verschiebung, coeff_verschiebung, coeff_mapAddHom]
  split_ifs <;> simp

end Verschiebung
end BigWittVector

end PaperLib
