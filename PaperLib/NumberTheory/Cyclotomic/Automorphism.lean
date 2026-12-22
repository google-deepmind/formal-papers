module

public import TauCeti.RingTheory.Cyclotomic.Bounds
public import TauCeti.RingTheory.Cyclotomic.Conjugation
public import TauCeti.RingTheory.Cyclotomic.Power

/-!
# Power Bases, Galois Automorphisms, and Conductor Towers of Cyclotomic Integer Rings

For a conductor $e \in \mathbb{N}$, `TauCeti.Cyclotomic e` models the cyclotomic integer ring
$\mathbb{Z}[X] / (\Phi_e(X))$ by canonical coefficient lists of length $\varphi(e)$. Building on
`TauCeti.RingTheory.Cyclotomic.Basic`, `TauCeti.RingTheory.Cyclotomic.Conjugation`, and
`TauCeti.RingTheory.Cyclotomic.Power`, this module develops the module-theoretic, Galois-theoretic,
and conductor-tower structure of `TauCeti.Cyclotomic e`:

1. **Domain structure, primitive generator, and free $\mathbb{Z}$-power basis**: at $e = 0$,
   `Cyclotomic 0` is subsingleton; for $e \ne 0$, `Cyclotomic e` is a characteristic-zero integral
   domain in which `zeta e` is a primitive $e$-th root of unity annihilated by $\Phi_e(X)$. For
   every $e \in \mathbb{N}$, the powers $1, \zeta_e, \dots, \zeta_e^{\varphi(e) - 1}$ form a free
   $\mathbb{Z}$-basis (`zetaBasis e`) whose coordinate functional is `Cyclotomic.coeff`, giving
   `Module.Free ℤ (Cyclotomic e)`, `Module.Finite ℤ (Cyclotomic e)`, and
   `Module.finrank ℤ (Cyclotomic e) = e.totient`.
2. **Compositional monoid, periodicity, and star compatibility of `powRingHom`**: coprime power
   substitutions compose multiplicatively (`powRingHom_comp`, `powRingHom_powRingHom`), depend on
   the exponent only modulo $e$ (`powRingHom_eq_of_modEq`), commute with `star`
   (`star_powRingHom`), and are bijective (`powRingHom_bijective`).
3. **Automorphism group and endomorphism rigidity**: for $e \ne 0$, every unit
   $u \in (\mathbb{Z}/e\mathbb{Z})^\times$ induces an explicit computable ring automorphism
   `unitRingEquiv u : Cyclotomic e ≃+* Cyclotomic e`. Every ring endomorphism of `Cyclotomic e`
   equals `(unitRingEquiv u).toRingHom` for a unique $u \in (\mathbb{Z}/e\mathbb{Z})^\times$
   (`existsUnique_unitRingEquiv_eq`) and is therefore automatically bijective
   (`ringHom_bijective`). Assembling `unitRingEquiv` yields the group isomorphism
   `unitsEquivAut e : (ZMod e)ˣ ≃* (Cyclotomic e ≃+* Cyclotomic e)` of cardinality $\varphi(e)$
   (`natCard_aut`), contrasted with the conductor-zero obstruction
   `natCard_units_zmod_zero_ne_natCard_aut_zero`.
4. **Conductor subring tower**: for $d \mid e$ with $e \ne 0$, Horner evaluation at
   $\zeta_e^{e / d}$ defines a computable injective ring homomorphism
   `subringHom hd : Cyclotomic d →+* Cyclotomic e` that is functorial along divisibility chains
   (`subringHom_refl`, `subringHom_comp`), commutes with `star` (`star_subringHom`), and
   intertwines `unitRingEquiv` with unit reduction `ZMod.castHom hd (ZMod d)`
   (`unitRingEquiv_subringHom`), with strictness witnessed by `not_surjective_subringHom_two_four`.

## Main declarations

- `PaperLib.Cyclotomic.instSubsingletonZero`, `PaperLib.Cyclotomic.instNontrivial`,
  `PaperLib.Cyclotomic.instIsDomain`, `PaperLib.Cyclotomic.instCharZero`: ring-theoretic collapse at
  conductor $0$ and characteristic-zero domain structure for $e \ne 0$.
- `PaperLib.Cyclotomic.zeta_pow_self`, `PaperLib.Cyclotomic.isPrimitiveRoot_zeta`,
  `PaperLib.Cyclotomic.eval₂_cyclotomic_zeta`, `PaperLib.Cyclotomic.coeff_zeta_pow_of_lt`,
  `PaperLib.Cyclotomic.sum_coeff_zsmul_zeta_pow`: multiplicative order, cyclotomic annihilation,
  and coordinate expansion in powers of `zeta e`.
- `PaperLib.Cyclotomic.zetaBasis`, `PaperLib.Cyclotomic.instModuleFreeInt`,
  `PaperLib.Cyclotomic.instModuleFiniteInt`, `PaperLib.Cyclotomic.finrank_int`: the canonical
  $\mathbb{Z}$-power basis of rank $\varphi(e)$.
- `PaperLib.Cyclotomic.powRingHom_one`, `PaperLib.Cyclotomic.powRingHom_comp`,
  `PaperLib.Cyclotomic.powRingHom_powRingHom`, `PaperLib.Cyclotomic.powRingHom_eq_of_modEq`,
  `PaperLib.Cyclotomic.star_powRingHom`, `PaperLib.Cyclotomic.powRingHom_bijective`: monoid laws,
  congruence invariance, conjugation compatibility, and bijectivity of `powRingHom`.
- `PaperLib.Cyclotomic.unitRingEquiv`, `PaperLib.Cyclotomic.existsUnique_unitRingEquiv_eq`,
  `PaperLib.Cyclotomic.ringHom_bijective`, `PaperLib.Cyclotomic.unitsEquivAut`,
  `PaperLib.Cyclotomic.natCard_aut`: computable unit automorphisms, endomorphism rigidity, and the
  canonical Galois group isomorphism $(\mathbb{Z}/e\mathbb{Z})^\times \simeq
  \mathrm{Aut}_{\mathrm{Ring}}(\mathbb{Z}[\zeta_e])$.
- `PaperLib.Cyclotomic.isPrimitiveRoot_zeta_pow_div`,
  `PaperLib.Cyclotomic.eval₂_cyclotomic_zeta_pow_div`, `PaperLib.Cyclotomic.subringHom`,
  `PaperLib.Cyclotomic.subringHom_injective`, `PaperLib.Cyclotomic.subringHom_refl`,
  `PaperLib.Cyclotomic.subringHom_comp`, `PaperLib.Cyclotomic.star_subringHom`,
  `PaperLib.Cyclotomic.unitRingEquiv_subringHom`: computable conductor-tower embeddings and their
  star and Galois equivariance.
- `PaperLib.Cyclotomic.unitRingEquiv_five_two_ne_refl`,
  `PaperLib.Cyclotomic.natCard_units_zmod_zero_ne_natCard_aut_zero`,
  `PaperLib.Cyclotomic.not_surjective_subringHom_two_four`: concrete non-vacuity and sharpness
  witnesses.

## References

- L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics
  **83**, Springer, 1997, `doi:10.1007/978-1-4612-1934-7`.
- J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften **322**,
  Springer, 1999, `doi:10.1007/978-3-662-03983-0`.
- W. Narkiewicz, *Elementary and Analytic Theory of Algebraic Numbers*, 3rd ed., Springer
  Monographs in Mathematics, Springer, 2004, `doi:10.1007/978-3-662-07001-7`.
- G. J. Janusz, *Algebraic Number Fields*, 2nd ed., Graduate Studies in Mathematics **7**,
  American Mathematical Society, 1995, `doi:10.1090/gsm/007`.
-/

public section

open Polynomial
open TauCeti (Cyclotomic)
open TauCeti.Cyclotomic

namespace PaperLib.Cyclotomic

/-! ## 1. Domain structure, primitive generator, and free power basis -/

section DomainAndPowerBasis

/-- At conductor `0`, `Nat.totient 0 = 0`, so `Cyclotomic 0` is the trivial zero ring. -/
scoped instance instSubsingletonZero : Subsingleton (Cyclotomic 0) :=
  ⟨fun _ _ ↦ ext fun j ↦ j.elim0⟩

/-- For any nonzero conductor `e`, `Cyclotomic e` is a nontrivial ring. -/
scoped instance instNontrivial {e : ℕ} [NeZero e] : Nontrivial (Cyclotomic e) :=
  ⟨⟨0, 1, fun h ↦ by
    have h0 := congrArg (fun x : Cyclotomic e ↦ x.coeff 0) h
    rw [coeff_zero, ← Int.cast_one, coeff_intCast] at h0
    simp at h0⟩⟩

/-- For any nonzero conductor `e`, `Cyclotomic e` embeds injectively into `ℂ` and is therefore an
integral domain. -/
scoped instance instIsDomain {e : ℕ} [NeZero e] : IsDomain (Cyclotomic e) :=
  Function.Injective.isDomain (complexEmbedding (e := e)) complexEmbedding_injective

/-- For any nonzero conductor `e`, `Cyclotomic e` has characteristic zero. -/
scoped instance instCharZero {e : ℕ} [NeZero e] : CharZero (Cyclotomic e) :=
  ⟨fun m n h ↦ by
    have h0 := congrArg (fun x : Cyclotomic e ↦ x.coeff 0) h
    rw [← Int.cast_natCast m, ← Int.cast_natCast n, coeff_intCast, coeff_intCast] at h0
    exact Int.ofNat.inj (by simpa using h0)⟩

/-- The distinguished generator `zeta e` satisfies `zeta e ^ e = 1` for every conductor `e : ℕ`
(including `e = 0`). -/
@[scoped simp, scoped grind =]
theorem zeta_pow_self (e : ℕ) : zeta e ^ e = 1 := by
  rcases eq_or_ne e 0 with rfl | he
  · exact pow_zero _
  · have : NeZero e := ⟨he⟩
    apply complexEmbedding_injective
    rw [map_pow, complexEmbedding_zeta, map_one]
    exact isPrimitiveRoot_complexRoot.pow_eq_one

private lemma zeta_pow_eq_of_modEq {e m n : ℕ} (hmn : m ≡ n [MOD e]) :
    zeta e ^ m = zeta e ^ n := by
  have hmod (k : ℕ) : zeta e ^ k = zeta e ^ (k % e) := by
    conv_lhs => rw [← Nat.div_add_mod k e]
    rw [pow_add, pow_mul, zeta_pow_self, one_pow, one_mul]
  rw [hmod m, hmod n, hmn]

/-- For nonzero `e`, the distinguished generator `zeta e` is a primitive `e`-th root of unity in
`Cyclotomic e`. -/
theorem isPrimitiveRoot_zeta (e : ℕ) [NeZero e] : IsPrimitiveRoot (zeta e) e :=
  IsPrimitiveRoot.of_map_of_injective (f := complexEmbedding (e := e))
    (by simpa using isPrimitiveRoot_complexRoot (e := e)) complexEmbedding_injective

/-- The distinguished generator `zeta e` is a root of the `e`-th cyclotomic polynomial `Φ_e(X)`
for every conductor `e : ℕ`. -/
@[scoped simp, scoped grind =]
theorem eval₂_cyclotomic_zeta (e : ℕ) :
    (Polynomial.cyclotomic e ℤ).eval₂ (Int.castRingHom (Cyclotomic e)) (zeta e) = 0 := by
  simpa using eval₂_cyclotomic_zeta_pow (Nat.coprime_one_right e)

/-- Below `φ(e)`, the `i`-th power-basis coordinate of `zeta e ^ j` is the Kronecker delta
`if i = j then 1 else 0`. -/
@[scoped simp]
theorem coeff_zeta_pow_of_lt {e j : ℕ} (hj : j < e.totient) (i : ℕ) :
    (zeta e ^ j).coeff i = if i = j then 1 else 0 := by
  have he : NeZero e := ⟨by rintro rfl; simp at hj⟩
  have heval : Polynomial.aeval (complexRoot e) ((zeta e ^ j).toPolynomial - X ^ j) = 0 := by
    rw [map_sub, ← complexEmbedding_apply, map_pow, complexEmbedding_zeta, map_pow, aeval_X,
      sub_self]
  have hdvd : cyclotomic e ℤ ∣ (zeta e ^ j).toPolynomial - X ^ j := by
    rw [cyclotomic_eq_minpoly isPrimitiveRoot_complexRoot (NeZero.pos e)]
    exact minpoly.isIntegrallyClosed_dvd
      (isPrimitiveRoot_complexRoot.isIntegral (NeZero.pos e)) heval
  have hdegX : (X ^ j : ℤ[X]).degree < (cyclotomic e ℤ).degree := by
    rw [degree_X_pow, degree_cyclotomic]
    exact WithBot.coe_lt_coe.mpr hj
  have hdeg : ((zeta e ^ j).toPolynomial - X ^ j).degree < (cyclotomic e ℤ).degree :=
    lt_of_le_of_lt (degree_sub_le _ _) (max_lt (degree_toPolynomial_lt _) hdegX)
  have hpoly : (zeta e ^ j).toPolynomial = X ^ j :=
    sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hdvd hdeg)
  rw [← coeff_toPolynomial, hpoly, coeff_X_pow]

private lemma coeff_sum_zsmul_zeta_pow {e : ℕ} (f : Fin e.totient → ℤ) (i : Fin e.totient) :
    (∑ j : Fin e.totient, f j • zeta e ^ (j : ℕ)).coeff i = f i := by
  rw [coeff_sum]
  have hterm (j : Fin e.totient) :
      (f j • zeta e ^ (j : ℕ)).coeff i = if i = j then f j else 0 := by
    rw [coeff_zsmul, coeff_zeta_pow_of_lt j.isLt]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, Fin.val_ne_of_ne hij]
  simp_rw [hterm]
  simp

/-- Every element of `Cyclotomic e` expands as the `ℤ`-linear combination of `1, ζ_e, …,
ζ_e ^ (φ(e) - 1)` weighted by `Cyclotomic.coeff`. -/
theorem sum_coeff_zsmul_zeta_pow {e : ℕ} (x : Cyclotomic e) :
    ∑ j : Fin e.totient, x.coeff j • zeta e ^ (j : ℕ) = x :=
  ext fun i ↦ coeff_sum_zsmul_zeta_pow (fun j ↦ x.coeff j) i

/-- Coordinate `ℤ`-linear equivalence between `Cyclotomic e` and `Fin e.totient → ℤ`. -/
private def coeffLinearEquiv (e : ℕ) : Cyclotomic e ≃ₗ[ℤ] (Fin e.totient → ℤ) where
  toFun x j := x.coeff j
  invFun f := ∑ j : Fin e.totient, f j • zeta e ^ (j : ℕ)
  map_add' x y := funext fun j ↦ coeff_add x y j
  map_smul' z x := funext fun j ↦ coeff_zsmul z x j
  left_inv x := sum_coeff_zsmul_zeta_pow x
  right_inv f := funext fun i ↦ coeff_sum_zsmul_zeta_pow f i

/-- The canonical `ℤ`-power basis `j ↦ zeta e ^ (j : ℕ)` of `Cyclotomic e`, indexed by
`Fin e.totient` with coordinate functional `Cyclotomic.coeff`. -/
noncomputable def zetaBasis (e : ℕ) : Module.Basis (Fin e.totient) ℤ (Cyclotomic e) :=
  Module.Basis.ofEquivFun (coeffLinearEquiv e)

/-- Coordinates with respect to `zetaBasis e` are the native ascending power-basis coefficients
`Cyclotomic.coeff`. -/
@[simp, grind =]
theorem zetaBasis_repr_apply {e : ℕ} (x : Cyclotomic e) (j : Fin e.totient) :
    (zetaBasis e).repr x j = x.coeff j := by
  rfl

/-- The `j`-th vector of `zetaBasis e` is `zeta e ^ (j : ℕ)`. -/
@[simp, grind =]
theorem zetaBasis_apply (e : ℕ) (j : Fin e.totient) :
    zetaBasis e j = zeta e ^ (j : ℕ) := by
  apply (zetaBasis e).repr.injective
  ext k
  rw [(zetaBasis e).repr_self, Finsupp.single_apply, zetaBasis_repr_apply,
    coeff_zeta_pow_of_lt j.isLt]
  rcases eq_or_ne j k with rfl | hjk
  · simp
  · simp [hjk.symm, Fin.val_ne_of_ne hjk.symm]

/-- Underlying family of `zetaBasis e` as the power map `j ↦ zeta e ^ (j : ℕ)`. -/
theorem zetaBasis_def (e : ℕ) :
    ⇑(zetaBasis e) = fun j : Fin e.totient ↦ zeta e ^ (j : ℕ) :=
  funext (zetaBasis_apply e)

/-- `Cyclotomic e` is a free `ℤ`-module for every conductor `e : ℕ`. -/
scoped instance instModuleFreeInt (e : ℕ) : Module.Free ℤ (Cyclotomic e) :=
  Module.Free.of_basis (zetaBasis e)

/-- `Cyclotomic e` is a finitely generated `ℤ`-module for every conductor `e : ℕ`. -/
scoped instance instModuleFiniteInt (e : ℕ) : Module.Finite ℤ (Cyclotomic e) :=
  Module.Finite.of_basis (zetaBasis e)

/-- The `ℤ`-rank (`Module.finrank`) of `Cyclotomic e` equals Euler's totient `e.totient` for every
`e : ℕ`. -/
@[scoped simp]
theorem finrank_int (e : ℕ) : Module.finrank ℤ (Cyclotomic e) = e.totient := by
  rw [Module.finrank_eq_card_basis (zetaBasis e), Fintype.card_fin]

/-- At conductor `0`, the root-coefficient bound over the empty exponent range equals `0`. -/
@[scoped simp, scoped grind =]
theorem rootCoeffBound_zero : rootCoeffBound 0 = 0 := by
  rw [rootCoeffBound_def]
  simp

/-- Every coordinate of `zeta e ^ k` (for arbitrary `k : ℕ` and `e : ℕ`, including `e = 0`) has
absolute value at most `rootCoeffBound e`. -/
theorem coeff_zeta_pow_natAbs_le_rootCoeffBound (e k j : ℕ) :
    ((zeta e ^ k).coeff j).natAbs ≤ rootCoeffBound e :=
  coeff_pow_natAbs_le_rootCoeffBound j

/-- Every coordinate of a finite sum `∑ i ∈ s, zeta e ^ k i` of powers of `zeta e` has absolute
value at most `s.card * rootCoeffBound e` for all `e, j : ℕ`. -/
theorem coeff_sum_zeta_pow_natAbs_le {e : ℕ} {ι : Type*} (s : Finset ι) (k : ι → ℕ) (j : ℕ) :
    ((∑ i ∈ s, zeta e ^ k i).coeff j).natAbs ≤ s.card * rootCoeffBound e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, coeff_add, Finset.card_insert_of_notMem ha,
      Nat.add_comm t.card 1, Nat.add_mul, one_mul]
    exact (Int.natAbs_add_le _ _).trans
      (Nat.add_le_add (coeff_zeta_pow_natAbs_le_rootCoeffBound e (k a) j) ih)

end DomainAndPowerBasis

/-! ## 2. Compositional monoid, periodicity, and conjugation compatibility of `powRingHom` -/

section PowRingHomMonoid

/-- Power substitution at exponent `1` is the identity ring homomorphism on `Cyclotomic e`. -/
@[scoped simp, scoped grind =]
theorem powRingHom_one (e : ℕ) :
    powRingHom (Nat.coprime_one_right e) = RingHom.id (Cyclotomic e) :=
  ringHom_ext (by simp)

/-- Composing two coprime power substitutions multiplies their exponents. -/
theorem powRingHom_comp {e m n : ℕ} (hm : e.Coprime m) (hn : e.Coprime n) :
    (powRingHom hm).comp (powRingHom hn) = powRingHom (hm.mul_right hn) :=
  ringHom_ext (by simp [pow_mul])

/-- Applying two coprime power substitutions in succession multiplies their exponents. -/
@[scoped simp, scoped grind =]
theorem powRingHom_powRingHom {e m n : ℕ} (hm : e.Coprime m) (hn : e.Coprime n)
    (x : Cyclotomic e) :
    powRingHom hm (powRingHom hn x) = powRingHom (hm.mul_right hn) x :=
  DFunLike.congr_fun (powRingHom_comp hm hn) x

/-- Coprime power substitutions depend on the exponent only modulo `e`. -/
theorem powRingHom_eq_of_modEq {e m n : ℕ} (hm : e.Coprime m) (hn : e.Coprime n)
    (hmn : m ≡ n [MOD e]) :
    powRingHom hm = powRingHom hn :=
  ringHom_ext (by simp [zeta_pow_eq_of_modEq hmn])

/-- Every coprime power substitution commutes with the canonical involution `star`. -/
@[scoped simp, scoped grind =]
theorem star_powRingHom {e n : ℕ} (hn : e.Coprime n) (x : Cyclotomic e) :
    star (powRingHom hn x) = powRingHom hn (star x) := by
  have hcomp :
      (starRingEnd (Cyclotomic e)).comp (powRingHom hn) =
        (powRingHom hn).comp (starRingEnd (Cyclotomic e)) :=
    ringHom_ext (by simp [starRingEnd_apply, pow_right_comm])
  exact DFunLike.congr_fun hcomp x

private lemma val_inv_mul_val_modEq {e : ℕ} [NeZero e] (u : (ZMod e)ˣ) :
    (u⁻¹ : (ZMod e)ˣ).val.val * u.val.val ≡ 1 [MOD e] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  simp

/-- Every coprime power substitution on `Cyclotomic e` is bijective (including at `e = 0`). -/
theorem powRingHom_bijective {e n : ℕ} (hn : e.Coprime n) :
    Function.Bijective (powRingHom hn) := by
  rcases eq_or_ne e 0 with rfl | he
  · have hn1 : n = 1 := (Nat.coprime_zero_left n).mp hn
    subst hn1
    rw [powRingHom_one]
    exact Function.bijective_id
  · have : NeZero e := ⟨he⟩
    let u : (ZMod e)ˣ := ZMod.unitOfCoprime n hn.symm
    have hm : e.Coprime (u⁻¹ : (ZMod e)ˣ).val.val := (ZMod.val_coe_unit_coprime u⁻¹).symm
    have hnu : n ≡ u.val.val [MOD e] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp [u]
    have hleft : (powRingHom hm).comp (powRingHom hn) = RingHom.id (Cyclotomic e) := by
      rw [powRingHom_comp,
        powRingHom_eq_of_modEq _ (Nat.coprime_one_right e)
          ((Nat.ModEq.mul_left _ hnu).trans (val_inv_mul_val_modEq u)),
        powRingHom_one]
    have hright : (powRingHom hn).comp (powRingHom hm) = RingHom.id (Cyclotomic e) := by
      rw [powRingHom_comp,
        powRingHom_eq_of_modEq _ (Nat.coprime_one_right e)
          ((Nat.ModEq.mul_right _ hnu).trans
            (mul_comm u.val.val (u⁻¹ : (ZMod e)ˣ).val.val ▸ val_inv_mul_val_modEq u)),
        powRingHom_one]
    exact ⟨Function.LeftInverse.injective (DFunLike.congr_fun hleft),
      Function.RightInverse.surjective (DFunLike.congr_fun hright)⟩

end PowRingHomMonoid

/-! ## 3. Automorphism group and endomorphism rigidity -/

section AutomorphismGroup

variable {e : ℕ}

/-- Computable ring automorphism of `Cyclotomic e` (`e ≠ 0`) associated to a unit `u : (ZMod e)ˣ`,
acting on `zeta e` as `ζ_e ↦ ζ_e ^ (u : ZMod e).val` with explicit inverse given by `u⁻¹`. -/
def unitRingEquiv [NeZero e] (u : (ZMod e)ˣ) : Cyclotomic e ≃+* Cyclotomic e where
  toFun := powRingHom (ZMod.val_coe_unit_coprime u).symm
  invFun := powRingHom (ZMod.val_coe_unit_coprime u⁻¹).symm
  left_inv x := by
    rw [powRingHom_powRingHom,
      powRingHom_eq_of_modEq _ (Nat.coprime_one_right e) (val_inv_mul_val_modEq u),
      powRingHom_one, RingHom.id_apply]
  right_inv x := by
    have hmod : u.val.val * (u⁻¹ : (ZMod e)ˣ).val.val ≡ 1 [MOD e] := by
      simpa using val_inv_mul_val_modEq u⁻¹
    rw [powRingHom_powRingHom,
      powRingHom_eq_of_modEq _ (Nat.coprime_one_right e) hmod,
      powRingHom_one, RingHom.id_apply]
  map_mul' := map_mul _
  map_add' := map_add _

/-- Underlying ring endomorphism of `unitRingEquiv u` as `powRingHom`. -/
theorem unitRingEquiv_def [NeZero e] (u : (ZMod e)ˣ) :
    (unitRingEquiv u).toRingHom = powRingHom (ZMod.val_coe_unit_coprime u).symm := by
  rfl

/-- Evaluation of `unitRingEquiv u` via `powRingHom`. Not `@[simp]`, so bundled `RingEquiv`
simplification (`unitRingEquiv_zeta`, `star_unitRingEquiv`) stays in `simp` normal form. -/
@[grind =]
theorem unitRingEquiv_apply [NeZero e] (u : (ZMod e)ˣ) (x : Cyclotomic e) :
    unitRingEquiv u x = powRingHom (ZMod.val_coe_unit_coprime u).symm x := by
  rfl

/-- `unitRingEquiv u` raises the distinguished generator `zeta e` to `(u : ZMod e).val`. -/
@[simp, grind =]
theorem unitRingEquiv_zeta [NeZero e] (u : (ZMod e)ˣ) :
    unitRingEquiv u (zeta e) = zeta e ^ (u : ZMod e).val :=
  powRingHom_zeta _

/-- Symmetrizing `unitRingEquiv u` inverts the unit `u`. -/
@[simp, grind =]
theorem unitRingEquiv_symm [NeZero e] (u : (ZMod e)ˣ) :
    (unitRingEquiv u).symm = unitRingEquiv u⁻¹ := by
  rfl

/-- The identity unit `1 : (ZMod e)ˣ` acts as the identity ring automorphism `1`. -/
@[simp, grind =]
theorem unitRingEquiv_one (e : ℕ) [NeZero e] :
    unitRingEquiv (1 : (ZMod e)ˣ) = 1 := by
  ext x
  have h1 : ((1 : (ZMod e)ˣ) : ZMod e).val ≡ 1 [MOD e] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp
  rw [unitRingEquiv_apply, powRingHom_eq_of_modEq _ (Nat.coprime_one_right e) h1,
    powRingHom_one, RingHom.id_apply, RingAut.one_apply]

/-- `unitRingEquiv` is a group homomorphism `(ZMod e)ˣ →* (Cyclotomic e ≃+* Cyclotomic e)`. -/
theorem unitRingEquiv_mul [NeZero e] (u v : (ZMod e)ˣ) :
    unitRingEquiv (u * v) = unitRingEquiv u * unitRingEquiv v := by
  apply RingEquiv.toRingHom_injective
  apply TauCeti.Cyclotomic.ringHom_ext
  have hmul : ((u * v : (ZMod e)ˣ) : ZMod e).val ≡
      (u : ZMod e).val * (v : ZMod e).val [MOD e] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp
  change unitRingEquiv (u * v) (zeta e) = unitRingEquiv u (unitRingEquiv v (zeta e))
  rw [unitRingEquiv_zeta, unitRingEquiv_zeta, map_pow, unitRingEquiv_zeta, ← pow_mul]
  exact zeta_pow_eq_of_modEq hmul

/-- Every Galois automorphism `unitRingEquiv u` commutes with `star`. -/
@[simp, grind =]
theorem star_unitRingEquiv [NeZero e] (u : (ZMod e)ˣ) (x : Cyclotomic e) :
    star (unitRingEquiv u x) = unitRingEquiv u (star x) :=
  star_powRingHom _ x

/-- Under `complexEmbedding`, `unitRingEquiv u` sends `zeta e` to
`complexRoot e ^ (u : ZMod e).val`. -/
@[grind =]
theorem complexEmbedding_unitRingEquiv_zeta [NeZero e] (u : (ZMod e)ˣ) :
    complexEmbedding (unitRingEquiv u (zeta e)) = complexRoot e ^ (u : ZMod e).val := by
  simp

/-- **Endomorphism rigidity of `Cyclotomic e`.** For `e ≠ 0`, every ring endomorphism
`φ : Cyclotomic e →+* Cyclotomic e` arises from a unique unit `u : (ZMod e)ˣ`. -/
theorem existsUnique_unitRingEquiv_eq [NeZero e] (φ : Cyclotomic e →+* Cyclotomic e) :
    ∃! u : (ZMod e)ˣ, (unitRingEquiv u).toRingHom = φ := by
  have hζ : IsPrimitiveRoot (zeta e) e := isPrimitiveRoot_zeta e
  have heval : (cyclotomic e ℤ).eval₂ (Int.castRingHom (Cyclotomic e)) (φ (zeta e)) = 0 := by
    have h0 := congrArg φ (eval₂_cyclotomic_zeta e)
    rw [Polynomial.hom_eval₂, map_zero, Subsingleton.elim (φ.comp _) (Int.castRingHom _)] at h0
    exact h0
  have hroot : IsRoot (cyclotomic e (Cyclotomic e)) (φ (zeta e)) := by
    rw [IsRoot.def, ← map_cyclotomic e (Int.castRingHom (Cyclotomic e)), eval_map]
    exact heval
  have he_ne : NeZero (e : Cyclotomic e) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne e)⟩
  have hprim : IsPrimitiveRoot (φ (zeta e)) e := isRoot_cyclotomic_iff.mp hroot
  obtain ⟨a, -, ha⟩ := hζ.eq_pow_of_pow_eq_one hprim.pow_eq_one
  have hacop : a.Coprime e :=
    (hζ.pow_iff_coprime (NeZero.pos e) a).mp (ha ▸ hprim)
  let u : (ZMod e)ˣ := ZMod.unitOfCoprime a hacop
  have hua : (u : ZMod e).val ≡ a [MOD e] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp [u]
  refine ⟨u, ?_, fun v hv ↦ ?_⟩
  · refine ringHom_ext ?_
    change unitRingEquiv u (zeta e) = φ (zeta e)
    rw [unitRingEquiv_apply, powRingHom_zeta, zeta_pow_eq_of_modEq hua, ha]
  · have hvz : zeta e ^ (v : ZMod e).val = zeta e ^ (u : ZMod e).val := by
      have h1 := DFunLike.congr_fun hv (zeta e)
      change unitRingEquiv v (zeta e) = φ (zeta e) at h1
      rw [unitRingEquiv_apply, powRingHom_zeta] at h1
      rw [h1, ← ha, zeta_pow_eq_of_modEq hua]
    exact Units.ext
      (ZMod.val_injective e (hζ.pow_inj (ZMod.val_lt (v : ZMod e)) (ZMod.val_lt (u : ZMod e)) hvz))

/-- For `e ≠ 0`, every ring endomorphism of `Cyclotomic e` is automatically bijective. -/
theorem ringHom_bijective [NeZero e] (φ : Cyclotomic e →+* Cyclotomic e) :
    Function.Bijective φ := by
  obtain ⟨u, rfl, -⟩ := existsUnique_unitRingEquiv_eq φ
  exact (unitRingEquiv u).bijective

/-- The canonical group isomorphism `(ZMod e)ˣ ≃* (Cyclotomic e ≃+* Cyclotomic e)` for `e ≠ 0`. -/
noncomputable def unitsEquivAut (e : ℕ) [NeZero e] :
    (ZMod e)ˣ ≃* (Cyclotomic e ≃+* Cyclotomic e) :=
  MulEquiv.ofBijective
    ({ toFun := unitRingEquiv (e := e)
       map_one' := unitRingEquiv_one e
       map_mul' := unitRingEquiv_mul } :
      (ZMod e)ˣ →* (Cyclotomic e ≃+* Cyclotomic e))
    ⟨fun u v huv ↦ by
      have hu : (unitRingEquiv u).toRingHom = (unitRingEquiv v).toRingHom :=
        congrArg RingEquiv.toRingHom huv
      exact (existsUnique_unitRingEquiv_eq (unitRingEquiv v).toRingHom).unique hu rfl,
     fun σ ↦
      let ⟨u, hu, _⟩ := existsUnique_unitRingEquiv_eq σ.toRingHom
      ⟨u, RingEquiv.toRingHom_injective hu⟩⟩

/-- Underlying map of `unitsEquivAut e` as `unitRingEquiv`. -/
theorem unitsEquivAut_def (e : ℕ) [NeZero e] :
    ⇑(unitsEquivAut e) = unitRingEquiv (e := e) := by
  rfl

/-- Applying `unitsEquivAut e` to a unit `u` yields `unitRingEquiv u`. -/
@[simp, grind =]
theorem unitsEquivAut_apply (e : ℕ) [NeZero e] (u : (ZMod e)ˣ) :
    unitsEquivAut e u = unitRingEquiv u := by
  rfl

/-- Inverting `unitsEquivAut e` on `unitRingEquiv u` recovers `u`. -/
@[simp, grind =]
theorem unitsEquivAut_symm_unitRingEquiv [NeZero e] (u : (ZMod e)ˣ) :
    (unitsEquivAut e).symm (unitRingEquiv u) = u :=
  (unitsEquivAut e).symm_apply_apply u

/-- Raising `zeta e` to the representative of `(unitsEquivAut e).symm σ` recovers `σ (zeta e)`. -/
@[simp, grind =]
theorem unitsEquivAut_symm_apply_zeta [NeZero e] (σ : Cyclotomic e ≃+* Cyclotomic e) :
    zeta e ^ ((unitsEquivAut e).symm σ : ZMod e).val = σ (zeta e) := by
  have h := DFunLike.congr_fun ((unitsEquivAut e).apply_symm_apply σ) (zeta e)
  rwa [unitsEquivAut_apply, unitRingEquiv_apply, powRingHom_zeta] at h

/-- For `e ≠ 0`, the ring automorphism group of `Cyclotomic e` is finite. -/
scoped instance instFiniteAut (e : ℕ) [NeZero e] : Finite (Cyclotomic e ≃+* Cyclotomic e) :=
  Finite.of_equiv (ZMod e)ˣ (unitsEquivAut e).toEquiv

/-- For `e ≠ 0`, the ring automorphism group of `Cyclotomic e` is commutative. -/
theorem aut_mul_comm {e : ℕ} [NeZero e] (σ τ : Cyclotomic e ≃+* Cyclotomic e) :
    σ * τ = τ * σ := by
  apply (unitsEquivAut e).symm.injective
  rw [map_mul, map_mul, mul_comm]

/-- For `e ≠ 0`, the ring automorphism group of `Cyclotomic e` has cardinality `e.totient`. -/
theorem natCard_aut (e : ℕ) [NeZero e] :
    Nat.card (Cyclotomic e ≃+* Cyclotomic e) = e.totient := by
  rw [← Nat.card_congr (unitsEquivAut e).toEquiv, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient]

/-- Non-triviality witness at conductor `5`: the unit `2 ∈ (ZMod 5)ˣ` induces a non-identity
automorphism of `Cyclotomic 5`. -/
theorem unitRingEquiv_five_two_ne_refl :
    unitRingEquiv (ZMod.unitOfCoprime 2 (by decide) : (ZMod 5)ˣ) ≠
      RingEquiv.refl (Cyclotomic 5) := by
  intro h
  have hz := congrArg (fun x : Cyclotomic 5 ↦ x.coeff 2) (DFunLike.congr_fun h (zeta 5))
  have hlt2 : 2 < Nat.totient 5 := by decide
  have hlt1 : 1 < Nat.totient 5 := by decide
  rw [unitRingEquiv_apply, powRingHom_zeta, RingEquiv.refl_apply] at hz
  have hval : ((ZMod.unitOfCoprime 2 (by decide) : (ZMod 5)ˣ) : ZMod 5).val = 2 := by decide
  rw [hval, coeff_zeta_pow_of_lt hlt2 2, ← pow_one (zeta 5), coeff_zeta_pow_of_lt hlt1 2] at hz
  simp at hz

/-- Conductor-zero boundary witness: `(ZMod 0)ˣ ≃* ℤˣ` has cardinality `2`, whereas
`Cyclotomic 0 ≃+* Cyclotomic 0` has cardinality `1`, so `[NeZero e]` is sharp in
`unitsEquivAut`. -/
theorem natCard_units_zmod_zero_ne_natCard_aut_zero :
    Nat.card (ZMod 0)ˣ ≠ Nat.card (Cyclotomic 0 ≃+* Cyclotomic 0) := by
  have h1 : Nat.card (ZMod 0)ˣ = 2 := by
    change Nat.card ℤˣ = 2
    rw [Nat.card_eq_fintype_card]
    decide
  let _ : Unique (Cyclotomic 0) := ⟨⟨0⟩, fun _ ↦ Subsingleton.elim _ _⟩
  have h2 : Nat.card (Cyclotomic 0 ≃+* Cyclotomic 0) = 1 := Nat.card_unique
  omega

end AutomorphismGroup

/-! ## 4. Conductor subring tower embeddings -/

section ConductorTower

/-- For `d ∣ e` with `e ≠ 0`, `zeta e ^ (e / d)` is a primitive `d`-th root of unity in
`Cyclotomic e`. -/
theorem isPrimitiveRoot_zeta_pow_div {e d : ℕ} [NeZero e] (hd : d ∣ e) :
    IsPrimitiveRoot (zeta e ^ (e / d)) d :=
  (isPrimitiveRoot_zeta e).pow (NeZero.pos e) (Nat.div_mul_cancel hd).symm

/-- For `d ∣ e` with `e ≠ 0`, `zeta e ^ (e / d)` is a root of the `d`-th cyclotomic polynomial
`Φ_d(X)` in `Cyclotomic e`. -/
theorem eval₂_cyclotomic_zeta_pow_div {e d : ℕ} [NeZero e] (hd : d ∣ e) :
    (Polynomial.cyclotomic d ℤ).eval₂ (Int.castRingHom (Cyclotomic e)) (zeta e ^ (e / d)) = 0 := by
  have : NeZero d := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne e) hd⟩
  exact (isPrimitiveRoot_zeta_pow_div hd).eval₂_cyclotomic (Int.castRingHom (Cyclotomic e))

/-- Computable conductor-tower ring homomorphism `Cyclotomic d →+* Cyclotomic e` for `d ∣ e`
(`e ≠ 0`), evaluating canonical coefficient vectors at `zeta e ^ (e / d)` via Horner's rule. -/
def subringHom {e d : ℕ} [NeZero e] (hd : d ∣ e) : Cyclotomic d →+* Cyclotomic e where
  toFun := evalCoeffs (Int.castRingHom (Cyclotomic e)) (zeta e ^ (e / d))
  map_one' := by
    rw [← evalRingHom_eq_evalCoeffs _ _ (eval₂_cyclotomic_zeta_pow_div hd)]
    exact map_one _
  map_zero' := by
    rw [← evalRingHom_eq_evalCoeffs _ _ (eval₂_cyclotomic_zeta_pow_div hd)]
    exact map_zero _
  map_add' x y := by
    simp only [← evalRingHom_eq_evalCoeffs _ _ (eval₂_cyclotomic_zeta_pow_div hd)]
    exact map_add _ x y
  map_mul' x y := by
    simp only [← evalRingHom_eq_evalCoeffs _ _ (eval₂_cyclotomic_zeta_pow_div hd)]
    exact map_mul _ x y

/-- Defining Horner evaluation formula for `subringHom hd`. -/
theorem subringHom_def {e d : ℕ} [NeZero e] (hd : d ∣ e) (x : Cyclotomic d) :
    subringHom hd x = evalCoeffs (Int.castRingHom (Cyclotomic e)) (zeta e ^ (e / d)) x := by
  rfl

/-- `subringHom hd` sends `zeta d` to `zeta e ^ (e / d)`. -/
@[simp, grind =]
theorem subringHom_zeta {e d : ℕ} [NeZero e] (hd : d ∣ e) :
    subringHom hd (zeta d) = zeta e ^ (e / d) := by
  rw [subringHom_def, ← evalRingHom_eq_evalCoeffs _ _ (eval₂_cyclotomic_zeta_pow_div hd),
    evalRingHom_zeta]

/-- Under `complexEmbedding`, `subringHom hd x` evaluates the coefficients of `x` at
`complexRoot e ^ (e / d)`. -/
@[simp, grind =]
theorem complexEmbedding_subringHom {e d : ℕ} [NeZero e] (hd : d ∣ e) (x : Cyclotomic d) :
    complexEmbedding (subringHom hd x) =
      evalCoeffs (Int.castRingHom ℂ) (complexRoot e ^ (e / d)) x := by
  rw [subringHom_def, RingHom.map_evalCoeffs]
  congr 1
  · exact RingHom.ext_int _ _
  · rw [map_pow, complexEmbedding_zeta]

/-- Compatibility of `subringHom hd` with `complexEmbedding`: there exists a unique unit
`u : (ZMod d)ˣ` intertwining `complexEmbedding ∘ subringHom hd` with
`complexEmbedding ∘ unitRingEquiv u` (namely the unique `u` with
`complexRoot e ^ (e / d) = complexRoot d ^ (u : ZMod d).val`). -/
theorem existsUnique_unitRingEquiv_complexEmbedding_subringHom {d e : ℕ} [NeZero d] [NeZero e]
    (hd : d ∣ e) :
    ∃! u : (ZMod d)ˣ,
      (complexEmbedding (e := e)).comp (subringHom hd) =
        (complexEmbedding (e := d)).comp (unitRingEquiv u).toRingHom := by
  have hω : IsPrimitiveRoot (complexRoot e ^ (e / d)) d :=
    (isPrimitiveRoot_complexRoot (e := e)).pow (NeZero.pos e) (Nat.div_mul_cancel hd).symm
  have hωd : IsPrimitiveRoot (complexRoot d) d := isPrimitiveRoot_complexRoot (e := d)
  obtain ⟨a, -, ha⟩ := hωd.eq_pow_of_pow_eq_one hω.pow_eq_one
  have hacop : a.Coprime d := (hωd.pow_iff_coprime (NeZero.pos d) a).mp (ha ▸ hω)
  let u : (ZMod d)ˣ := ZMod.unitOfCoprime a hacop
  have hua : (u : ZMod d).val ≡ a [MOD d] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp [u]
  refine ⟨u, ?_, fun v hv ↦ ?_⟩
  · refine ringHom_ext ?_
    simp only [RingHom.comp_apply, subringHom_zeta, map_pow, complexEmbedding_zeta,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, unitRingEquiv_zeta]
    have hpow : zeta d ^ (u : ZMod d).val = zeta d ^ a := zeta_pow_eq_of_modEq hua
    have hpowc := congrArg (complexEmbedding (e := d)) hpow
    rw [map_pow, map_pow, complexEmbedding_zeta] at hpowc
    rw [hpowc, ha]
  · have hvz := DFunLike.congr_fun hv (zeta d)
    simp only [RingHom.comp_apply, subringHom_zeta, map_pow, complexEmbedding_zeta,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, unitRingEquiv_zeta] at hvz
    have hpow : zeta d ^ (u : ZMod d).val = zeta d ^ a := zeta_pow_eq_of_modEq hua
    have hpowc := congrArg (complexEmbedding (e := d)) hpow
    rw [map_pow, map_pow, complexEmbedding_zeta, ha] at hpowc
    have hvu : complexRoot d ^ (v : ZMod d).val = complexRoot d ^ (u : ZMod d).val :=
      hvz.symm.trans hpowc.symm
    exact Units.ext
      (ZMod.val_injective d (hωd.pow_inj (ZMod.val_lt (v : ZMod d)) (ZMod.val_lt (u : ZMod d)) hvu))

/-- Every conductor-tower homomorphism `subringHom hd : Cyclotomic d →+* Cyclotomic e` (`d ∣ e`,
`e ≠ 0`) is injective. -/
theorem subringHom_injective {e d : ℕ} [NeZero e] (hd : d ∣ e) :
    Function.Injective (subringHom hd) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (NeZero.ne e) hd)
  have hω : IsPrimitiveRoot (complexRoot e ^ (e / d)) d :=
    (isPrimitiveRoot_complexRoot (e := e)).pow (NeZero.pos e) (Nat.div_mul_cancel hd).symm
  intro x y hxy
  have hzero : complexEmbedding (subringHom hd (x - y)) = 0 := by
    rw [map_sub, hxy, sub_self, map_zero]
  rw [complexEmbedding_subringHom, evalCoeffs_eq_eval₂, ← algebraMap_int_eq, ← aeval_def] at hzero
  have hdvd : cyclotomic d ℤ ∣ (x - y).toPolynomial := by
    rw [cyclotomic_eq_minpoly hω hd_pos]
    exact minpoly.isIntegrallyClosed_dvd (hω.isIntegral hd_pos) hzero
  have hp : (x - y).toPolynomial = 0 :=
    eq_zero_of_dvd_of_degree_lt hdvd (degree_toPolynomial_lt (x - y))
  apply sub_eq_zero.mp
  ext j
  rw [← coeff_toPolynomial, hp, Polynomial.coeff_zero, coeff_zero]

/-- Along `dvd_refl e`, `subringHom` is the identity ring homomorphism on `Cyclotomic e`. -/
@[simp, grind =]
theorem subringHom_refl (e : ℕ) [NeZero e] :
    subringHom (dvd_refl e) = RingHom.id (Cyclotomic e) :=
  ringHom_ext (by simp [Nat.div_self (NeZero.pos e)])

/-- Functoriality of `subringHom` along a chain of conductor divisibilities `d₁ ∣ d₂ ∣ e`. -/
theorem subringHom_comp {d₁ d₂ e : ℕ} [NeZero d₂] [NeZero e] (hd₁ : d₁ ∣ d₂) (hd₂ : d₂ ∣ e) :
    (subringHom hd₂).comp (subringHom hd₁) = subringHom (hd₁.trans hd₂) := by
  refine ringHom_ext ?_
  simp only [RingHom.comp_apply, subringHom_zeta, map_pow, ← pow_mul]
  obtain ⟨k, rfl⟩ := hd₁
  obtain ⟨m, rfl⟩ := hd₂
  have hd₁_pos : 0 < d₁ :=
    Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (NeZero.ne (d₁ * k)) (dvd_mul_right d₁ k))
  rw [Nat.mul_div_cancel_left m (NeZero.pos (d₁ * k)), Nat.mul_div_cancel_left k hd₁_pos,
    mul_assoc, Nat.mul_div_cancel_left (k * m) hd₁_pos, mul_comm m k]

/-- Applying two conductor-tower embeddings in succession composes their divisibilities. -/
@[simp, grind =]
theorem subringHom_subringHom {d₁ d₂ e : ℕ} [NeZero d₂] [NeZero e]
    (hd₁ : d₁ ∣ d₂) (hd₂ : d₂ ∣ e) (x : Cyclotomic d₁) :
    subringHom hd₂ (subringHom hd₁ x) = subringHom (hd₁.trans hd₂) x :=
  DFunLike.congr_fun (subringHom_comp hd₁ hd₂) x

/-- Every conductor-tower embedding `subringHom hd` commutes with `star`. -/
@[simp, grind =]
theorem star_subringHom {e d : ℕ} [NeZero e] (hd : d ∣ e) (x : Cyclotomic d) :
    star (subringHom hd x) = subringHom hd (star x) := by
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (NeZero.ne e) hd)
  have he_pos : 1 ≤ e := NeZero.pos e
  have hcomp :
      (starRingEnd (Cyclotomic e)).comp (subringHom hd) =
        (subringHom hd).comp (starRingEnd (Cyclotomic d)) := by
    refine ringHom_ext ?_
    simp only [RingHom.comp_apply, starRingEnd_apply, subringHom_zeta, star_zeta,
      map_pow, ← pow_mul]
    set q := e / d
    have hqd : q * d = e := Nat.div_mul_cancel hd
    have hlhs : zeta e ^ ((e - 1) * q) * zeta e ^ q = 1 := by
      rw [← pow_add, ← add_one_mul, Nat.sub_add_cancel he_pos, pow_mul, zeta_pow_self, one_pow]
    have hrhs : zeta e ^ q * zeta e ^ (q * (d - 1)) = 1 := by
      rw [← pow_add, ← mul_one_add, Nat.add_comm 1, Nat.sub_add_cancel hd_pos, hqd, zeta_pow_self]
    calc
      zeta e ^ ((e - 1) * q)
        = zeta e ^ ((e - 1) * q) * (zeta e ^ q * zeta e ^ (q * (d - 1))) := by rw [hrhs, mul_one]
      _ = (zeta e ^ ((e - 1) * q) * zeta e ^ q) * zeta e ^ (q * (d - 1)) := by rw [mul_assoc]
      _ = zeta e ^ (q * (d - 1)) := by rw [hlhs, one_mul]
  exact DFunLike.congr_fun hcomp x

/-- Galois naturality of `subringHom`: applying `unitRingEquiv u` after `subringHom hd` agrees with
restricting `u : (ZMod e)ˣ` along `ZMod.castHom hd (ZMod d)` and then applying `subringHom hd`. -/
theorem unitRingEquiv_subringHom {d e : ℕ} [NeZero d] [NeZero e] (hd : d ∣ e)
    (u : (ZMod e)ˣ) (x : Cyclotomic d) :
    unitRingEquiv u (subringHom hd x) =
      subringHom hd (unitRingEquiv (Units.map (ZMod.castHom hd (ZMod d)).toMonoidHom u) x) := by
  let u_d : (ZMod d)ˣ := Units.map (ZMod.castHom hd (ZMod d)).toMonoidHom u
  have hcomp :
      (unitRingEquiv u).toRingHom.comp (subringHom hd) =
        (subringHom hd).comp (unitRingEquiv u_d).toRingHom := by
    refine ringHom_ext ?_
    change unitRingEquiv u (subringHom hd (zeta d)) = subringHom hd (unitRingEquiv u_d (zeta d))
    rw [subringHom_zeta, map_pow, unitRingEquiv_apply, powRingHom_zeta,
      unitRingEquiv_apply, powRingHom_zeta, map_pow, subringHom_zeta, ← pow_mul, ← pow_mul]
    have hmod_d : (u : ZMod e).val ≡ (u_d : ZMod d).val [MOD d] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp [u_d]
    have hmul : (e / d) * (u : ZMod e).val ≡ (e / d) * (u_d : ZMod d).val [MOD (e / d) * d] := by
      simp only [Nat.ModEq, Nat.mul_mod_mul_left]
      exact congrArg ((e / d) * ·) hmod_d
    have hmod_e : (e / d) * (u : ZMod e).val ≡ (e / d) * (u_d : ZMod d).val [MOD e] := by
      rwa [Nat.div_mul_cancel hd] at hmul
    rw [mul_comm (u : ZMod e).val (e / d)]
    exact zeta_pow_eq_of_modEq hmod_e
  exact DFunLike.congr_fun hcomp x

/-- Strictness witness for the conductor tower: `subringHom : Cyclotomic 2 →+* Cyclotomic 4`
(`ℤ ↪ ℤ[i]`) is not surjective. -/
theorem not_surjective_subringHom_two_four :
    ¬ Function.Surjective (subringHom (e := 4) (d := 2) (by decide)) := by
  rintro hsurj
  obtain ⟨x, hx⟩ := hsurj (zeta 4)
  have hx_eq : x = (x.coeff 0 : Cyclotomic 2) := by
    conv_lhs => rw [← sum_coeff_zsmul_zeta_pow x]
    rw [Fintype.sum_eq_single ⟨0, by decide⟩]
    · simp
    · intro j hj
      exfalso
      have hjlt : (j : ℕ) < 1 := lt_of_lt_of_eq j.isLt (by decide)
      exact hj (Fin.ext (by change (j : ℕ) = 0; omega))
  rw [hx_eq, map_intCast] at hx
  have hc := congrArg (fun y : Cyclotomic 4 ↦ y.coeff 1) hx
  have hlt : 1 < Nat.totient 4 := by decide
  rw [coeff_intCast, ← pow_one (zeta 4), coeff_zeta_pow_of_lt hlt 1] at hc
  simp at hc

end ConductorTower

end PaperLib.Cyclotomic
