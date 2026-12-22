module

public import PaperLib.KnotTheory.JonesPolynomial.TorusLinks
public import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Geometric
public import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Polynomial
public import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Positive
public import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Symmetrizer
public import TauCeti.KnotTheory.Hecke.Trace
public import TauCeti.KnotTheory.Markov.Conway

import TauCeti.KnotTheory.Hecke
import TauCeti.KnotTheory.Homfly.Alexander
import TauCeti.KnotTheory.Markov.Alexander

/-!
# Ocneanu–Hecke Realization, Symmetries, and Multiplicativity of HOMFLY

Shared-strand factorization of Markov traces on $\mathcal{H}_\infty(R, q)$, closed-braid skein
uniqueness, rank-one specialization, and universal nonvanishing of HOMFLY, total-degree parity and
mirror $R$-algebra involutions on two-variable Laurent polynomials, and parity, mirror, reversal,
connected-sum, disjoint-union, and classical-knot formulas for HOMFLY and the Seifert-matrix Conway
polynomial.

## Main declarations

- `PaperLib.InfiniteTypeAHeckeAlgebra.IsMarkovTrace.map_mul_shift_of_mem_stage_succ`,
  `PaperLib.InfiniteTypeAHeckeAlgebra.braidHom_castAdd`,
  `PaperLib.InfiniteTypeAHeckeAlgebra.coe_braidHom_natAdd`,
  `PaperLib.MarkovBraid.heckeTrace_connectedSum`, `PaperLib.MarkovBraid.heckeTrace_disjointUnion`.
- `PaperLib.MarkovBraid.eq_reducedHomfly_of_skein`, `PaperLib.MarkovBraid.eq_homfly_of_skein`,
  `PaperLib.MarkovBraid.homflySpecialization_one_reducedHomfly`,
  `PaperLib.MarkovBraid.reducedHomfly_ne_zero`, `PaperLib.MarkovBraid.homfly_ne_zero`.
- `PaperLib.KnotTheory.homflyParityEquiv`, `PaperLib.KnotTheory.homflyMirrorEquiv`.
- `PaperLib.MarkovBraid.homflyParityEquiv_reducedHomfly`,
  `PaperLib.MarkovBraid.coeff_reducedHomfly_eq_zero_of_odd`,
  `PaperLib.MarkovBraid.reducedHomfly_mirror`, `PaperLib.MarkovBraid.conwayPolynomial_mirror`,
  `PaperLib.MarkovBraid.reducedHomfly_reverse`, `PaperLib.MarkovBraid.conwayPolynomial_reverse`,
  `PaperLib.MarkovBraid.reducedHomfly_connectedSum`,
  `PaperLib.MarkovBraid.reducedHomfly_disjointUnion`,
  `PaperLib.MarkovBraid.conwayPolynomial_connectedSum`,
  `PaperLib.MarkovBraid.reducedHomfly_figureEightBraid`.
-/

public noncomputable section

open scoped LaurentPolynomial Polynomial

namespace PaperLib

open TauCeti

namespace InfiniteTypeAHeckeAlgebra

open TauCeti.InfiniteTypeAHeckeAlgebra

section SharedFactorization

variable {R : Type*} [CommRing R] {q : Rˣ} {z : R}
  {τ : InfiniteTypeAHeckeAlgebra R q →ₗ[R] R}

/-- **Shared-strand factorization of Hecke Markov traces**: if $x$ lies in the $(n + 1)$-strand
stage $\mathcal{H}_{n+1}(R, q)$ (on strands $0, \dots, n$) and $y \in \mathcal{H}_\infty(R, q)$ is
shifted onto strands $n, n + 1, \dots$ (sharing strand $n$), then
$\tau(x \cdot \mathrm{sh}_n(y)) = \tau(x) \cdot \tau(y)$. -/
theorem IsMarkovTrace.map_mul_shift_of_mem_stage_succ (hτ : IsMarkovTrace z τ) {n : ℕ}
    {x : InfiniteTypeAHeckeAlgebra R q} (hx : x ∈ stage R q (n + 1))
    (y : InfiniteTypeAHeckeAlgebra R q) :
    τ (x * shift R q n y) = τ x * τ y := by
  let f : InfiniteTypeAHeckeAlgebra R q →ₗ[R] R :=
    τ ∘ₗ LinearMap.mulLeft R x ∘ₗ (shift R q n).toLinearMap
  have hf : ∀ w, f w = τ (x * shift R q n w) := fun _ ↦ rfl
  refine (hf y).symm.trans <| LinearMap.mem_eqLocus.1 <| Submodule.eq_top_iff'.1
    (eq_top_of_algebraMap_mem_of_mul_T_mul_mem (P := LinearMap.eqLocus f (τ x • τ))
      (fun r ↦ LinearMap.mem_eqLocus.2 ?_) (fun m ih d hd e he ↦ LinearMap.mem_eqLocus.2 ?_)) y
  · simp [hf, Algebra.algebraMap_eq_smul_one, hτ.map_one, mul_comm]
  · have hd' : shift R q n d ∈ stage R q (m + n + 1) :=
      stage_mono (by omega) (shift_mem_stage n hd)
    have he' : shift R q n e ∈ stage R q (m + n + 1) :=
      stage_mono (by omega) (shift_mem_stage n he)
    have hde : τ (x * shift R q n (d * e)) = τ x * τ (d * e) :=
      LinearMap.mem_eqLocus.1 (ih ((Subalgebra.mem_toSubmodule _).2 (mul_mem hd he)))
    rw [hf, LinearMap.smul_apply, smul_eq_mul]
    calc τ (x * shift R q n (d * T q m * e))
        = τ ((x * shift R q n d) * T q (m + n) * shift R q n e) := by
          simp only [map_mul (shift R q n), shift_T, mul_assoc]
      _ = z * τ (shift R q n e * (x * shift R q n d)) :=
          hτ.map_mul_T_mul (mul_mem (stage_mono (by omega) hx) hd') he'
      _ = z * τ (x * shift R q n (d * e)) := by
          rw [hτ.map_mul_comm, mul_assoc, ← map_mul (shift R q n)]
      _ = τ x * τ (d * T q m * e) := by
          rw [hde, hτ.map_mul_comm d e, hτ.map_mul_T_mul hd he, mul_left_comm]

/-- Placing a braid on the bottom $n + 1$ strands via `BraidGroup.castAdd` preserves its image in
`InfiniteTypeAHeckeAlgebra R q`. -/
@[simp, grind =]
theorem braidHom_castAdd {n : ℕ} (m : ℕ) (b : BraidGroup (n + 1)) :
    braidHom R q (n + m + 1) (BraidGroup.castAdd m b) = braidHom R q (n + 1) b := by
  have h : (braidHom R q (n + m + 1)).comp (BraidGroup.castAdd m) = braidHom R q (n + 1) :=
    BraidGroup.hom_ext fun i ↦ by simp
  exact DFunLike.congr_fun h b

/-- Shifting a braid onto the top $m + 1$ strands via `BraidGroup.natAdd n` shifts its image in
`InfiniteTypeAHeckeAlgebra R q` by `shift R q n`. -/
@[simp, grind =]
theorem coe_braidHom_natAdd (n : ℕ) {m : ℕ} (b : BraidGroup (m + 1)) :
    (braidHom R q (n + m + 1) (BraidGroup.natAdd n b) : InfiniteTypeAHeckeAlgebra R q) =
      shift R q n (braidHom R q (m + 1) b) := by
  have h : (braidHom R q (n + m + 1)).comp (BraidGroup.natAdd n) =
      (Units.map (shift R q n).toMonoidHom).comp (braidHom R q (m + 1)) :=
    BraidGroup.hom_ext fun i ↦ Units.ext (by simp [Nat.add_comm])
  exact congrArg Units.val (DFunLike.congr_fun h b)

end SharedFactorization

end InfiniteTypeAHeckeAlgebra

namespace MarkovBraid

open TauCeti.MarkovBraid

section HeckeFactorization

open TauCeti.BraidGroup TauCeti.InfiniteTypeAHeckeAlgebra PaperLib.InfiniteTypeAHeckeAlgebra

variable {R : Type*} [CommRing R] {q : Rˣ} {z : R}
  {τ : InfiniteTypeAHeckeAlgebra R q →ₗ[R] R}

/-- **Multiplicativity of normalized Hecke Markov traces under connected sum**: for any Hecke
Markov trace $\tau$, scalar $C \in R$, and writhe unit $l \in R^\times$,
$\mathrm{HT}_{\tau, C, l}(\beta_1 \# \beta_2) =
\mathrm{HT}_{\tau, C, l}(\beta_1) \cdot \mathrm{HT}_{\tau, C, l}(\beta_2)$. -/
theorem heckeTrace_connectedSum (hτ : IsMarkovTrace z τ) (C : R) (l : Rˣ)
    (β₁ β₂ : MarkovBraid) :
    (β₁.connectedSum β₂).heckeTrace τ C l =
      β₁.heckeTrace τ C l * β₂.heckeTrace τ C l := by
  rcases β₁ with ⟨n, b₁⟩; rcases β₂ with ⟨m, b₂⟩
  simp only [connectedSum_mk, heckeTrace_def, map_mul, BraidGroup.exponentSum_castAdd,
    BraidGroup.exponentSum_natAdd, toAdd_mul, zpow_add, Units.val_mul, pow_add,
    braidHom_castAdd, coe_braidHom_natAdd]
  rw [PaperLib.InfiniteTypeAHeckeAlgebra.IsMarkovTrace.map_mul_shift_of_mem_stage_succ
    hτ (braidHom_mem_stage b₁)]
  ring

/-- **Factorization of normalized Hecke Markov traces under disjoint union**: for any Hecke Markov
trace $\tau$, scalar $C \in R$, and writhe unit $l \in R^\times$,
$\mathrm{HT}_{\tau, C, l}(\beta_1 \sqcup \beta_2) =
C \cdot \mathrm{HT}_{\tau, C, l}(\beta_1) \cdot \mathrm{HT}_{\tau, C, l}(\beta_2)$. -/
theorem heckeTrace_disjointUnion (hτ : IsMarkovTrace z τ) (C : R) (l : Rˣ)
    (β₁ β₂ : MarkovBraid) :
    (β₁.disjointUnion β₂).heckeTrace τ C l =
      C * β₁.heckeTrace τ C l * β₂.heckeTrace τ C l := by
  rcases β₁ with ⟨n, b₁⟩; rcases β₂ with ⟨m, b₂⟩
  simp only [disjointUnion_mk, heckeTrace_def, map_mul, BraidGroup.exponentSum_castAdd,
    BraidGroup.exponentSum_strandIncl, BraidGroup.exponentSum_natAdd, toAdd_mul, zpow_add,
    Units.val_mul, pow_add, pow_one, braidHom_castAdd, braidHom_strandIncl, coe_braidHom_natAdd]
  rw [hτ.map_mul_shift (braidHom_mem_stage b₁)]; ring

end HeckeFactorization

section HomflyOcneanu

open TauCeti.BraidGroup TauCeti.KnotTheory _root_.LaurentPolynomial

/-- The reduced HOMFLY polynomial of any `1`-strand closed braid is `1`. -/
@[simp]
theorem reducedHomfly_one_strand (K : Type*) [Field K] (b : BraidGroup 1) :
    reducedHomfly K ⟨0, b⟩ = 1 := by
  rw [BraidGroup.eq_one_of_le_one le_rfl b, reducedHomfly_one, pow_zero]

/-- The unreduced HOMFLY polynomial of any `1`-strand closed braid equals `homflyUnknot K`. -/
@[simp]
theorem homfly_one_strand (K : Type*) [Field K] (b : BraidGroup 1) :
    homfly K ⟨0, b⟩ = homflyUnknot K := by
  rw [BraidGroup.eq_one_of_le_one le_rfl b, homfly_one, pow_one]

/-- **Closed-braid skein uniqueness for reduced HOMFLY**: any Markov-invariant function into
`LaurentPolynomial (LaurentPolynomial K)` satisfying the oriented HOMFLY skein relation, the
strand-inclusion rule with factor `homflyUnknot K`, and `F ⟨0, 1⟩ = 1` equals `reducedHomfly K`. -/
theorem eq_reducedHomfly_of_skein {K : Type*} [Field K]
    {F : MarkovBraid → LaurentPolynomial (LaurentPolynomial K)}
    (hF : ∀ β γ, MarkovEquiv β γ → F β = F γ)
    (hFs : ∀ n (c : BraidGroup (n + 1)) (i : Fin n),
      T 1 * F ⟨n, sigma (n := n + 1) i * c⟩ -
          T (-1) * F ⟨n, (sigma (n := n + 1) i)⁻¹ * c⟩ = C (T 1) * F ⟨n, c⟩)
    (hFι : ∀ n (b : BraidGroup (n + 1)), F ⟨n + 1, strandIncl b⟩ = homflyUnknot K * F ⟨n, b⟩)
    (h₁ : F ⟨0, 1⟩ = 1) :
    F = fun β ↦ β.reducedHomfly K :=
  eq_of_skein (genericUnit (LaurentPolynomial K)) (C (T 1)) (homflyUnknot K) hF
    (fun _ _ h ↦ h.reducedHomfly_eq K)
    (fun n c i ↦ by simpa only [smul_eq_mul, genericUnit_val, genericUnit_inv] using hFs n c i)
    (fun n c i ↦ by
      simpa only [smul_eq_mul, genericUnit_val, genericUnit_inv, one_mul] using
        reducedHomfly_skein K 1 c i)
    (fun n b ↦ by simpa only [smul_eq_mul] using hFι n b)
    (fun n b ↦ by simpa only [smul_eq_mul] using reducedHomfly_strandIncl K b)
    (h₁.trans (by simp))

/-- **Closed-braid skein uniqueness for unreduced HOMFLY**: any Markov-invariant function into
`LaurentPolynomial (LaurentPolynomial K)` satisfying the oriented HOMFLY skein relation, the
strand-inclusion rule with factor `homflyUnknot K`, and `F ⟨0, 1⟩ = homflyUnknot K` equals
`homfly K`. -/
theorem eq_homfly_of_skein {K : Type*} [Field K]
    {F : MarkovBraid → LaurentPolynomial (LaurentPolynomial K)}
    (hF : ∀ β γ, MarkovEquiv β γ → F β = F γ)
    (hFs : ∀ n (c : BraidGroup (n + 1)) (i : Fin n),
      T 1 * F ⟨n, sigma (n := n + 1) i * c⟩ -
          T (-1) * F ⟨n, (sigma (n := n + 1) i)⁻¹ * c⟩ = C (T 1) * F ⟨n, c⟩)
    (hFι : ∀ n (b : BraidGroup (n + 1)), F ⟨n + 1, strandIncl b⟩ = homflyUnknot K * F ⟨n, b⟩)
    (h₁ : F ⟨0, 1⟩ = homflyUnknot K) :
    F = fun β ↦ β.homfly K :=
  eq_of_skein (genericUnit (LaurentPolynomial K)) (C (T 1)) (homflyUnknot K) hF
    (fun _ _ h ↦ h.homfly_eq K)
    (fun n c i ↦ by simpa only [smul_eq_mul, genericUnit_val, genericUnit_inv] using hFs n c i)
    (fun n c i ↦ by
      simpa only [smul_eq_mul, genericUnit_val, genericUnit_inv, one_mul] using
        homfly_skein K 1 c i)
    (fun n b ↦ by simpa only [smul_eq_mul] using hFι n b)
    (fun n b ↦ by simpa only [smul_eq_mul] using homfly_strandIncl K b)
    (h₁.trans (by simp))

/-- **Rank-one specialization of reduced HOMFLY**: for every field $K$ and every Markov braid
$\beta$, the $\mathfrak{sl}_1$ specialization $a \mapsto q$, $z \mapsto q - q^{-1}$ sends
$P_K(\beta)$ to $1$. -/
theorem homflySpecialization_one_reducedHomfly (K : Type*) [Field K] (β : MarkovBraid) :
    homflySpecialization K 1 (β.reducedHomfly K) = 1 := by
  let q : (RatFunc K)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  have hsum1 : (∑ a : Fin 1, jimboWeight q a) = 1 := by simp [jimboWeight_def]
  rw [homflySpecialization_reducedHomfly K β 0]
  refine congrFun (eq_of_skein (R := RatFunc K) (M := RatFunc K) q ((q : RatFunc K) - ↑q⁻¹) 1
    (F := fun γ : MarkovBraid ↦ γ.jimboReducedTrace (N := 1) q) (G := fun _ ↦ (1 : RatFunc K))
    (fun _ _ h ↦ h.jimboReducedTrace_eq q) (fun _ _ _ ↦ rfl)
    (fun n c i ↦ by
      simpa only [smul_eq_mul, pow_one, one_mul] using jimboReducedTrace_skein (N := 1) q 1 c i)
    (fun _ _ _ ↦ by simp [q])
    (fun n b ↦ by simp only [jimboReducedTrace_def, jimboTrace_def,
      BraidGroup.exponentSum_strandIncl, jimboWeightedTrace_strandIncl, hsum1, div_one, mul_one,
      one_smul])
    (fun _ _ ↦ by simp)
    (by rw [jimboReducedTrace_one q (by rw [hsum1]; exact one_ne_zero), pow_zero])) β

/-- **Universal nonvanishing of the reduced HOMFLY polynomial**: over every field $K$,
$P_K(\beta) \neq 0$ for every Markov braid $\beta$. -/
theorem reducedHomfly_ne_zero (K : Type*) [Field K] (β : MarkovBraid) :
    β.reducedHomfly K ≠ 0 := fun h ↦ by
  have h1 := homflySpecialization_one_reducedHomfly K β; rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- **Universal nonvanishing of the unreduced HOMFLY polynomial**: over every field $K$,
$\widetilde{P}_K(\beta) \neq 0$ for every Markov braid $\beta$. -/
theorem homfly_ne_zero (K : Type*) [Field K] (β : MarkovBraid) : β.homfly K ≠ 0 :=
  homflyUnknot_mul_reducedHomfly K β ▸
    mul_ne_zero (homflyUnknot_ne_zero K) (reducedHomfly_ne_zero K β)

end HomflyOcneanu

end MarkovBraid

namespace KnotTheory

open _root_.LaurentPolynomial TauCeti.KnotTheory

section Involutions

private theorem units_neg_one_zpow_val {A : Type*} [Ring A] (k : ℤ) :
    (((-1 : Aˣ) ^ k : Aˣ) : A) = (-1 : A) ^ k.natAbs := by
  cases k with
  | ofNat _ => simp
  | negSucc _ => simp [zpow_negSucc]

private theorem odd_natAbs_of_odd {k : ℤ} (h : Odd k) : Odd k.natAbs := by
  rw [← Nat.not_even_iff_odd]; rintro ⟨m, hm⟩
  rcases Int.natAbs_eq k with hk | hk <;> obtain ⟨r, hr⟩ := h <;> omega

section Ring

variable (R : Type*) [CommRing R]

private def homflyParityAlgHom :
    LaurentPolynomial (LaurentPolynomial R) →ₐ[R] LaurentPolynomial (LaurentPolynomial R) :=
  ((rescale (LaurentPolynomial R) (-1 : (LaurentPolynomial R)ˣ)).restrictScalars R).comp
    (AddMonoidAlgebra.mapAlgHom ℤ (rescale R (-1 : Rˣ)))

private theorem coeff_homflyParityAlgHom (P : LaurentPolynomial (LaurentPolynomial R)) (j k : ℤ) :
    ((homflyParityAlgHom R P).coeff j).coeff k =
      (-1 : R) ^ (j + k).natAbs * (P.coeff j).coeff k := by
  change ((rescale (LaurentPolynomial R) (-1 : (LaurentPolynomial R)ˣ)
    (AddMonoidAlgebra.mapAlgHom ℤ (rescale R (-1 : Rˣ)) P)).coeff j).coeff k = _
  rw [coeff_rescale, units_neg_one_zpow_val,
    ← map_one (C : R →+* LaurentPolynomial R), ← map_neg C, ← map_pow C, coeff_C_mul,
    show (AddMonoidAlgebra.mapAlgHom ℤ (rescale R (-1 : Rˣ)) P).coeff j =
      rescale R (-1 : Rˣ) (P.coeff j) from rfl,
    coeff_rescale, ← mul_assoc, ← units_neg_one_zpow_val (A := R) j, ← Units.val_mul,
    ← zpow_add, units_neg_one_zpow_val]

private theorem homflyParityAlgHom_comp_self :
    (homflyParityAlgHom R).comp (homflyParityAlgHom R) = AlgHom.id R _ := by
  refine AlgHom.ext fun P ↦ ?_
  ext j k
  rw [AlgHom.comp_apply, AlgHom.id_apply, coeff_homflyParityAlgHom, coeff_homflyParityAlgHom,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- The **total-degree parity involution** $\vartheta_R$ on two-variable Laurent polynomials
`(R[z, z⁻¹])[a, a⁻¹]`, realized as an $R$-algebra automorphism sending $a \mapsto -a$ and
$z \mapsto -z$. -/
def homflyParityEquiv :
    LaurentPolynomial (LaurentPolynomial R) ≃ₐ[R] LaurentPolynomial (LaurentPolynomial R) :=
  AlgEquiv.ofAlgHom (homflyParityAlgHom R) (homflyParityAlgHom R)
    (homflyParityAlgHom_comp_self R) (homflyParityAlgHom_comp_self R)

/-- Defining formula of `PaperLib.KnotTheory.homflyParityEquiv`. -/
theorem homflyParityEquiv_def (P : LaurentPolynomial (LaurentPolynomial R)) :
    homflyParityEquiv R P =
      rescale (LaurentPolynomial R) (-1 : (LaurentPolynomial R)ˣ)
        (AddMonoidAlgebra.mapAlgHom ℤ (rescale R (-1 : Rˣ)) P) := by
  change homflyParityAlgHom R P = _; rfl

/-- The total-degree parity automorphism `homflyParityEquiv R` is self-inverse. -/
@[simp]
theorem homflyParityEquiv_symm : (homflyParityEquiv R).symm = homflyParityEquiv R :=
  AlgEquiv.ext fun _ ↦ rfl

/-- The total-degree parity automorphism `homflyParityEquiv R` is an involution. -/
@[simp, grind =]
theorem homflyParityEquiv_apply_apply (P : LaurentPolynomial (LaurentPolynomial R)) :
    homflyParityEquiv R (homflyParityEquiv R P) = P :=
  (homflyParityEquiv R).symm_apply_apply P

/-- Action of `homflyParityEquiv R` on `T j` ($a^j \mapsto (-1)^{|j|} a^j$). -/
@[simp, grind =]
theorem homflyParityEquiv_T (j : ℤ) :
    homflyParityEquiv R (T j) = (-1) ^ j.natAbs * T j := by
  rw [homflyParityEquiv_def, mapAlgHom_T, rescale_T, units_neg_one_zpow_val]
  simp only [map_pow, map_neg, map_one]

/-- Action of `homflyParityEquiv R` on inner Laurent polynomials `C p` ($z \mapsto -z$). -/
theorem homflyParityEquiv_C (p : LaurentPolynomial R) :
    homflyParityEquiv R (C p) = C (rescale R (-1 : Rˣ) p) := by
  rw [homflyParityEquiv_def, mapAlgHom_C, rescale_C]

/-- Action of `homflyParityEquiv R` on inner Laurent monomials `C (T k)`. -/
@[simp, grind =]
theorem homflyParityEquiv_C_T (k : ℤ) :
    homflyParityEquiv R (C (T k)) = (-1) ^ k.natAbs * C (T k) := by
  rw [homflyParityEquiv_C, rescale_T, units_neg_one_zpow_val]
  simp only [map_mul, map_pow, map_neg, map_one]

/-- Coefficient formula for `homflyParityEquiv`: the coefficient of $a^j z^k$ is multiplied by
$(-1)^{\lvert j + k \rvert}$. -/
theorem coeff_homflyParityEquiv (P : LaurentPolynomial (LaurentPolynomial R)) (j k : ℤ) :
    ((homflyParityEquiv R P).coeff j).coeff k =
      (-1 : R) ^ (j + k).natAbs * (P.coeff j).coeff k :=
  coeff_homflyParityAlgHom R P j k

private def homflyMirrorAlgHom :
    LaurentPolynomial (LaurentPolynomial R) →ₐ[R] LaurentPolynomial (LaurentPolynomial R) :=
  (AlgEquiv.restrictScalars R (invert (R := LaurentPolynomial R))).toAlgHom.comp
    (AddMonoidAlgebra.mapAlgHom ℤ (rescale R (-1 : Rˣ)))

private theorem coeff_homflyMirrorAlgHom (P : LaurentPolynomial (LaurentPolynomial R)) (j k : ℤ) :
    ((homflyMirrorAlgHom R P).coeff j).coeff k =
      (-1 : R) ^ k.natAbs * (P.coeff (-j)).coeff k := by
  change ((invert (AddMonoidAlgebra.mapAlgHom ℤ (rescale R (-1 : Rˣ)) P)).coeff j).coeff k = _
  rw [invert_apply,
    show (AddMonoidAlgebra.mapAlgHom ℤ (rescale R (-1 : Rˣ)) P).coeff (-j) =
      rescale R (-1 : Rˣ) (P.coeff (-j)) from rfl,
    coeff_rescale, units_neg_one_zpow_val]

private theorem homflyMirrorAlgHom_comp_self :
    (homflyMirrorAlgHom R).comp (homflyMirrorAlgHom R) = AlgHom.id R _ := by
  refine AlgHom.ext fun P ↦ ?_
  ext j k
  rw [AlgHom.comp_apply, AlgHom.id_apply, coeff_homflyMirrorAlgHom, coeff_homflyMirrorAlgHom,
    neg_neg, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- The **HOMFLY mirror involution** $\mu_R$ on two-variable Laurent polynomials
`(R[z, z⁻¹])[a, a⁻¹]`, realized as an $R$-algebra automorphism sending $a \mapsto a^{-1}$ and
$z \mapsto -z$. -/
def homflyMirrorEquiv :
    LaurentPolynomial (LaurentPolynomial R) ≃ₐ[R] LaurentPolynomial (LaurentPolynomial R) :=
  AlgEquiv.ofAlgHom (homflyMirrorAlgHom R) (homflyMirrorAlgHom R)
    (homflyMirrorAlgHom_comp_self R) (homflyMirrorAlgHom_comp_self R)

/-- Defining formula of `PaperLib.KnotTheory.homflyMirrorEquiv`. -/
theorem homflyMirrorEquiv_def (P : LaurentPolynomial (LaurentPolynomial R)) :
    homflyMirrorEquiv R P =
      invert (AddMonoidAlgebra.mapAlgHom ℤ (rescale R (-1 : Rˣ)) P) := by
  change homflyMirrorAlgHom R P = _; rfl

/-- The HOMFLY mirror automorphism `homflyMirrorEquiv R` is self-inverse. -/
@[simp]
theorem homflyMirrorEquiv_symm : (homflyMirrorEquiv R).symm = homflyMirrorEquiv R :=
  AlgEquiv.ext fun _ ↦ rfl

/-- The HOMFLY mirror automorphism `homflyMirrorEquiv R` is an involution. -/
@[simp, grind =]
theorem homflyMirrorEquiv_apply_apply (P : LaurentPolynomial (LaurentPolynomial R)) :
    homflyMirrorEquiv R (homflyMirrorEquiv R P) = P :=
  (homflyMirrorEquiv R).symm_apply_apply P

/-- Action of `homflyMirrorEquiv R` on outer Laurent monomials `T j` ($a^j \mapsto a^{-j}$). -/
@[simp, grind =]
theorem homflyMirrorEquiv_T (j : ℤ) : homflyMirrorEquiv R (T j) = T (-j) := by
  rw [homflyMirrorEquiv_def, mapAlgHom_T, invert_T]

/-- Action of `homflyMirrorEquiv R` on inner Laurent polynomials `C p` ($z \mapsto -z$). -/
theorem homflyMirrorEquiv_C (p : LaurentPolynomial R) :
    homflyMirrorEquiv R (C p) = C (rescale R (-1 : Rˣ) p) := by
  rw [homflyMirrorEquiv_def, mapAlgHom_C, invert_C]

/-- Action of `homflyMirrorEquiv R` on inner Laurent monomials `C (T k)`. -/
@[simp, grind =]
theorem homflyMirrorEquiv_C_T (k : ℤ) :
    homflyMirrorEquiv R (C (T k)) = (-1) ^ k.natAbs * C (T k) := by
  rw [homflyMirrorEquiv_C, rescale_T, units_neg_one_zpow_val]
  simp only [map_mul, map_pow, map_neg, map_one]

/-- Coefficient formula for `homflyMirrorEquiv`: the coefficient of $a^j z^k$ in $\mu_R(P)$ is
$(-1)^{\lvert k \rvert}$ times the coefficient of $a^{-j} z^k$ in $P$. -/
theorem coeff_homflyMirrorEquiv (P : LaurentPolynomial (LaurentPolynomial R)) (j k : ℤ) :
    ((homflyMirrorEquiv R P).coeff j).coeff k =
      (-1 : R) ^ k.natAbs * (P.coeff (-j)).coeff k :=
  coeff_homflyMirrorAlgHom R P j k

/-- Over a nontrivial commutative ring $R$, `homflyMirrorEquiv R` is not `AlgEquiv.refl`. -/
theorem homflyMirrorEquiv_ne_refl [Nontrivial R] : homflyMirrorEquiv R ≠ AlgEquiv.refl := fun h ↦ by
  have hT : homflyMirrorEquiv R (T 1) = (AlgEquiv.refl : _ ≃ₐ[R] _) (T 1) :=
    congrArg (fun φ ↦ φ (T 1)) h
  rw [homflyMirrorEquiv_T] at hT; exact T_sub_T_ne_zero (by omega) (sub_eq_zero.mpr hT.symm)

end Ring

/-- Whenever $(2 : R) \neq 0$, `homflyParityEquiv R` is distinct from `AlgEquiv.refl`. -/
theorem homflyParityEquiv_ne_refl {R : Type*} [CommRing R] (hchar : (2 : R) ≠ 0) :
    homflyParityEquiv R ≠ AlgEquiv.refl := fun h ↦ by
  let f : LaurentPolynomial (LaurentPolynomial R) := T 1
  have hT : ((homflyParityEquiv R f).coeff 1).coeff 0 = (f.coeff 1).coeff 0 :=
    congrArg (fun φ : _ ≃ₐ[R] _ ↦ ((φ f).coeff 1).coeff 0) h
  have h1 : (f.coeff 1).coeff 0 = 1 := by
    change ((T 1 : LaurentPolynomial (LaurentPolynomial R)).coeff 1).coeff 0 = 1
    rw [T_apply, ite_eq_left rfl, coeff_one, ite_eq_left rfl]
  rw [coeff_homflyParityEquiv, h1] at hT; norm_num at hT; exact hchar (by linear_combination -hT)

/-- `homflyUnknot K` is fixed by the total-degree parity involution. -/
@[simp]
theorem homflyParityEquiv_homflyUnknot (K : Type*) [Field K] :
    homflyParityEquiv K (homflyUnknot K) = homflyUnknot K := by
  rw [homflyUnknot_def, map_mul, map_sub, homflyParityEquiv_T, homflyParityEquiv_T,
    homflyParityEquiv_C_T]
  norm_num; ring

/-- `homflyUnknot K` is fixed by the HOMFLY mirror involution. -/
@[simp]
theorem homflyMirrorEquiv_homflyUnknot (K : Type*) [Field K] :
    homflyMirrorEquiv K (homflyUnknot K) = homflyUnknot K := by
  rw [homflyUnknot_def, map_mul, map_sub, homflyMirrorEquiv_T, homflyMirrorEquiv_T,
    homflyMirrorEquiv_C_T]
  norm_num; ring

end Involutions

end KnotTheory

namespace MarkovBraid

open TauCeti.MarkovBraid
open TauCeti.BraidGroup TauCeti.KnotTheory PaperLib.KnotTheory _root_.LaurentPolynomial

section Symmetries

/-- **Total-degree parity of the reduced HOMFLY polynomial**: $P_K(\beta)$ is fixed by
`homflyParityEquiv K` ($a \mapsto -a$, $z \mapsto -z$). -/
@[simp]
theorem homflyParityEquiv_reducedHomfly (K : Type*) [Field K] (β : MarkovBraid) :
    homflyParityEquiv K (β.reducedHomfly K) = β.reducedHomfly K := by
  refine congrFun (eq_reducedHomfly_of_skein
    (F := fun γ ↦ homflyParityEquiv K (γ.reducedHomfly K))
    (fun _ _ h ↦ congrArg (homflyParityEquiv K) (h.reducedHomfly_eq K))
    (fun n c i ↦ ?_)
    (fun n b ↦ by rw [reducedHomfly_strandIncl, map_mul, homflyParityEquiv_homflyUnknot])
    (by simp)) β
  have hsk := congrArg (homflyParityEquiv K) (reducedHomfly_skein K 1 c i)
  rw [one_mul, one_mul, one_mul, map_sub, map_mul, map_mul, map_mul, homflyParityEquiv_T,
    homflyParityEquiv_T, homflyParityEquiv_C_T] at hsk
  norm_num at hsk; linear_combination -hsk

/-- **Total-degree parity of the unreduced HOMFLY polynomial**: $\widetilde{P}_K(\beta)$ is fixed
by `homflyParityEquiv K`. -/
@[simp]
theorem homflyParityEquiv_homfly (K : Type*) [Field K] (β : MarkovBraid) :
    homflyParityEquiv K (β.homfly K) = β.homfly K := by
  rw [← homflyUnknot_mul_reducedHomfly, map_mul, homflyParityEquiv_homflyUnknot,
    homflyParityEquiv_reducedHomfly]

/-- Over a field $K$ with $(2 : K) \neq 0$, every monomial $a^j z^k$ of odd total degree $j + k$
has coefficient zero in the reduced HOMFLY polynomial $P_K(\beta)$. -/
theorem coeff_reducedHomfly_eq_zero_of_odd {K : Type*} [Field K] (hchar : (2 : K) ≠ 0)
    (β : MarkovBraid) {j k : ℤ} (hodd : Odd (j + k)) :
    ((β.reducedHomfly K).coeff j).coeff k = 0 := by
  have hp := congrArg (fun P ↦ (P.coeff j).coeff k) (homflyParityEquiv_reducedHomfly K β)
  rw [coeff_homflyParityEquiv, (odd_natAbs_of_odd hodd).neg_one_pow, neg_one_mul] at hp
  exact (mul_eq_zero.mp (show (2 : K) * _ = 0 by linear_combination -hp)).resolve_left hchar

/-- **Mirror law for the reduced HOMFLY polynomial**: $P_K(\beta^*) = \mu_K(P_K(\beta))$. -/
@[simp]
theorem reducedHomfly_mirror (K : Type*) [Field K] (β : MarkovBraid) :
    β.mirror.reducedHomfly K = homflyMirrorEquiv K (β.reducedHomfly K) := by
  have h := eq_reducedHomfly_of_skein
    (F := fun γ ↦ homflyMirrorEquiv K (γ.mirror.reducedHomfly K))
    (fun _ _ h ↦ congrArg (homflyMirrorEquiv K) (h.mirror.reducedHomfly_eq K))
    (fun n c i ↦ ?_)
    (fun n b ↦ by rw [mirror_mk, mirror_strandIncl, reducedHomfly_strandIncl, map_mul,
      homflyMirrorEquiv_homflyUnknot, mirror_mk])
    (by simp)
  · simpa only [homflyMirrorEquiv_apply_apply] using congrArg (homflyMirrorEquiv K) (congrFun h β)
  · have hsk := congrArg (homflyMirrorEquiv K) (reducedHomfly_skein K 1 (BraidGroup.mirror c) i)
    rw [one_mul, one_mul, one_mul, map_sub, map_mul, map_mul, map_mul, homflyMirrorEquiv_T,
      homflyMirrorEquiv_T, homflyMirrorEquiv_C_T] at hsk
    norm_num at hsk
    simp only [mirror_mk, map_mul, map_inv, BraidGroup.mirror_sigma, inv_inv]
    linear_combination -hsk

/-- **Mirror law for the unreduced HOMFLY polynomial**:
$\widetilde{P}_K(\beta^*) = \mu_K(\widetilde{P}_K(\beta))$. -/
@[simp]
theorem homfly_mirror (K : Type*) [Field K] (β : MarkovBraid) :
    β.mirror.homfly K = homflyMirrorEquiv K (β.homfly K) := by
  rw [← homflyUnknot_mul_reducedHomfly, ← homflyUnknot_mul_reducedHomfly, reducedHomfly_mirror,
    map_mul, homflyMirrorEquiv_homflyUnknot]

/-- The reduced HOMFLY polynomial of an amphicheiral Markov braid is invariant under
`homflyMirrorEquiv K`. -/
theorem IsAmphicheiral.homflyMirrorEquiv_reducedHomfly (K : Type*) [Field K] {β : MarkovBraid}
    (h : β.IsAmphicheiral) :
    homflyMirrorEquiv K (β.reducedHomfly K) = β.reducedHomfly K := by
  rw [← reducedHomfly_mirror, ((isAmphicheiral_iff β).mp h).symm.reducedHomfly_eq K]

private theorem neg_one_pow_orbitCount_swap_mul_sub_one {n : ℕ} {a b : Fin (n + 1)} (hab : a ≠ b)
    (π : Equiv.Perm (Fin (n + 1))) :
    (-1 : ℤ[X]) ^ (orbitCount (Equiv.swap a b * π) - 1) =
      -((-1 : ℤ[X]) ^ (orbitCount π - 1)) := by
  have hpos : 0 < orbitCount π := Equiv.Perm.orbitCount_pos π
  have hpos' : 0 < orbitCount (Equiv.swap a b * π) := Equiv.Perm.orbitCount_pos _
  by_cases hsc : π.SameCycle a b
  · have hc := orbitCount_swap_mul_of_sameCycle hab hsc
    rw [show orbitCount (Equiv.swap a b * π) - 1 = (orbitCount π - 1) + 1 by omega, pow_succ]; ring
  · have hc := orbitCount_swap_mul_add_one_of_not_sameCycle hsc
    rw [show orbitCount π - 1 = (orbitCount (Equiv.swap a b * π) - 1) + 1 by omega, pow_succ]; ring

/-- **Mirror law for the Seifert-matrix Conway polynomial**:
$\nabla(\beta^*) = (-1)^{c(\beta) - 1} \nabla(\beta)$. -/
@[simp]
theorem conwayPolynomial_mirror (β : MarkovBraid) :
    β.mirror.conwayPolynomial = (-1 : ℤ[X]) ^ (β.componentCount - 1) * β.conwayPolynomial := by
  let F : MarkovBraid → ℤ[X] :=
    fun γ ↦ (-1 : ℤ[X]) ^ (γ.componentCount - 1) * γ.mirror.conwayPolynomial
  have h := eq_of_skein (R := ℤ[X]) (M := ℤ[X]) 1 Polynomial.X 0
    (F := F) (G := conwayPolynomial)
    (fun _ _ h ↦ by dsimp only [F]; rw [h.componentCount_eq, h.mirror.conwayPolynomial_eq])
    (fun _ _ h ↦ h.conwayPolynomial_eq) (fun n c i ↦ ?_)
    (fun n c i ↦ by
      simpa only [smul_eq_mul, inv_one, Units.val_one, one_mul] using conwayPolynomial_skein 1 c i)
    (fun n b ↦ by simp [F]) (fun n b ↦ by simp) (by simp [F])
  · have hβ := congrFun h β; dsimp only [F] at hβ
    have hsq : (-1 : ℤ[X]) ^ (β.componentCount - 1) * (-1 : ℤ[X]) ^ (β.componentCount - 1) =
        1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (-1 : ℤ[X]) ^ (β.componentCount - 1) * hβ -
      β.mirror.conwayPolynomial * hsq
  · simp only [F, inv_one, Units.val_one, smul_eq_mul, one_mul]
    have hpos_perm : componentCount ⟨n, sigma (n := n + 1) i * c⟩ =
        orbitCount (Equiv.swap (strand (n := n + 1) i) (strandSucc (n := n + 1) i) *
          permHom (n + 1) c) := by
      rw [componentCount_eq_orbitCount, map_mul, permHom_sigma, transposition_eq_swap]
    have hneg_perm : componentCount ⟨n, (sigma (n := n + 1) i)⁻¹ * c⟩ =
        orbitCount (Equiv.swap (strand (n := n + 1) i) (strandSucc (n := n + 1) i) *
          permHom (n + 1) c) := by
      rw [componentCount_eq_orbitCount, map_mul, map_inv, permHom_sigma,
        inv_eq_of_mul_eq_one_right (transposition_mul_self (n := n + 1) i), transposition_eq_swap]
    rw [hpos_perm, hneg_perm, neg_one_pow_orbitCount_swap_mul_sub_one
      (strand_ne_strandSucc (n := n + 1) i), ← componentCount_eq_orbitCount ⟨n, c⟩]
    simp only [mirror_mk, map_mul, map_inv, BraidGroup.mirror_sigma, inv_inv]
    have hsk := conwayPolynomial_skein (n := n) 1 (BraidGroup.mirror c) i
    simp only [one_mul] at hsk
    linear_combination (-1 : ℤ[X]) ^ (componentCount ⟨n, c⟩ - 1) * hsk

private theorem markovEquiv_reverse_mul_sigma {n : ℕ} (c : BraidGroup (n + 1)) (i : Fin n) :
    MarkovEquiv ⟨n, BraidGroup.reverse c * sigma (n := n + 1) i⟩
      ⟨n, sigma (n := n + 1) i * BraidGroup.reverse c⟩ := by
  simpa [mul_assoc] using
    (IsMarkovMove.conj (sigma (n := n + 1) i * BraidGroup.reverse c)
      (sigma (n := n + 1) i)⁻¹).markovEquiv

private theorem markovEquiv_reverse_mul_sigma_inv {n : ℕ} (c : BraidGroup (n + 1)) (i : Fin n) :
    MarkovEquiv ⟨n, BraidGroup.reverse c * (sigma (n := n + 1) i)⁻¹⟩
      ⟨n, (sigma (n := n + 1) i)⁻¹ * BraidGroup.reverse c⟩ := by
  simpa [mul_assoc] using
    (IsMarkovMove.conj ((sigma (n := n + 1) i)⁻¹ * BraidGroup.reverse c)
      (sigma (n := n + 1) i)).markovEquiv

/-- **Orientation-reversal invariance of the reduced HOMFLY polynomial**:
$P_K(\beta^{\mathrm{rev}}) = P_K(\beta)$. -/
@[simp]
theorem reducedHomfly_reverse (K : Type*) [Field K] (β : MarkovBraid) :
    β.reverse.reducedHomfly K = β.reducedHomfly K := by
  refine congrFun (eq_reducedHomfly_of_skein (F := fun γ ↦ γ.reverse.reducedHomfly K)
    (fun _ _ h ↦ h.reverse.reducedHomfly_eq K)
    (fun n c i ↦ by
      rw [reverse_mk, reverse_mk, reverse_mk, BraidGroup.reverse_mul, BraidGroup.reverse_mul,
        BraidGroup.reverse_inv, BraidGroup.reverse_sigma,
        (markovEquiv_reverse_mul_sigma c i).reducedHomfly_eq K,
        (markovEquiv_reverse_mul_sigma_inv c i).reducedHomfly_eq K]
      simpa only [one_mul] using reducedHomfly_skein K 1 (BraidGroup.reverse c) i)
    (fun n b ↦ by simp) (by simp)) β

/-- **Orientation-reversal invariance of the unreduced HOMFLY polynomial**:
$\widetilde{P}_K(\beta^{\mathrm{rev}}) = \widetilde{P}_K(\beta)$. -/
@[simp]
theorem homfly_reverse (K : Type*) [Field K] (β : MarkovBraid) :
    β.reverse.homfly K = β.homfly K := by
  rw [← homflyUnknot_mul_reducedHomfly, ← homflyUnknot_mul_reducedHomfly, reducedHomfly_reverse]

/-- **Orientation-reversal invariance of the Seifert-matrix Conway polynomial**:
$\nabla(\beta^{\mathrm{rev}}) = \nabla(\beta)$. -/
@[simp]
theorem conwayPolynomial_reverse (β : MarkovBraid) :
    β.reverse.conwayPolynomial = β.conwayPolynomial := by
  refine congrFun (eq_of_skein (R := ℤ[X]) (M := ℤ[X]) 1 Polynomial.X 0
    (F := fun γ ↦ γ.reverse.conwayPolynomial) (G := conwayPolynomial)
    (fun _ _ h ↦ h.reverse.conwayPolynomial_eq) (fun _ _ h ↦ h.conwayPolynomial_eq)
    (fun n c i ↦ by
      simp only [inv_one, Units.val_one, smul_eq_mul, one_mul, reverse_mk, BraidGroup.reverse_mul,
        BraidGroup.reverse_inv, BraidGroup.reverse_sigma,
        (markovEquiv_reverse_mul_sigma c i).conwayPolynomial_eq,
        (markovEquiv_reverse_mul_sigma_inv c i).conwayPolynomial_eq]
      simpa only [one_mul] using conwayPolynomial_skein 1 (BraidGroup.reverse c) i)
    (fun n c i ↦ by
      simpa only [smul_eq_mul, inv_one, Units.val_one, one_mul] using conwayPolynomial_skein 1 c i)
    (fun n b ↦ by simp) (fun n b ↦ by simp) (by simp)) β

end Symmetries

section Multiplicativity

open TauCeti.InfiniteTypeAHeckeAlgebra

private theorem homflySpecialization_reducedHomfly_eq_heckeTrace (K : Type*) [Field K] (N : ℕ)
    (β : MarkovBraid) :
    let q : (RatFunc K)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
    let δ : RatFunc K := ∑ a : Fin (N + 1), jimboWeight q a
    homflySpecialization K (N + 1) (β.reducedHomfly K) =
      β.heckeTrace (ocneanuTrace (RatFunc K) q (δ⁻¹ * ↑(q ^ (N + 1)))) δ (q ^ (N + 1))⁻¹ := by
  intro q δ
  let a : (RatFunc K)ˣ := q ^ (N + 1)
  let ev := homflySpecialization K (N + 1)
  have hδ : δ ≠ 0 := jimboWeight_sum_X_ne_zero N
  have hpos : δ * (↑a⁻¹ : RatFunc K) * (δ⁻¹ * (a : RatFunc K)) = 1 := by
    calc δ * (↑a⁻¹ : RatFunc K) * (δ⁻¹ * (a : RatFunc K))
        = (δ * δ⁻¹) * ((↑a⁻¹ : RatFunc K) * (a : RatFunc K)) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hδ, a.inv_mul, mul_one]
  have hneg : δ * (↑(a⁻¹)⁻¹ : RatFunc K) *
      (δ⁻¹ * (a : RatFunc K) - ((q : RatFunc K) - ↑q⁻¹)) = 1 := by
    have hsum : ((q : RatFunc K) - ↑q⁻¹) * δ = (a : RatFunc K) - ↑a⁻¹ := by
      simpa only [a, Units.val_pow_eq_pow_val, inv_pow] using jimboWeight_sum (N := N + 1) q
    rw [inv_inv]
    calc δ * (a : RatFunc K) * (δ⁻¹ * (a : RatFunc K) - ((q : RatFunc K) - ↑q⁻¹))
        = (δ * δ⁻¹) * ((a : RatFunc K) * (a : RatFunc K)) -
            (a : RatFunc K) * (((q : RatFunc K) - ↑q⁻¹) * δ) := by ring
      _ = (a : RatFunc K) * (↑a⁻¹ : RatFunc K) := by rw [mul_inv_cancel₀ hδ, hsum]; ring
      _ = 1 := a.mul_inv
  refine congrFun (eq_heckeTrace_of_skein
    (isMarkovTrace_ocneanuTrace (δ⁻¹ * (a : RatFunc K))) hpos hneg
    (F := fun γ ↦ ev (γ.reducedHomfly K)) (fun _ _ h ↦ congrArg ev (h.reducedHomfly_eq K))
    (fun n c i ↦ ?_)
    (fun n b ↦ by
      simp only [ev, reducedHomfly_strandIncl, map_mul, homflySpecialization_homflyUnknot, δ, q])
    (by simp [ev])) β
  have hsk := congrArg ev (reducedHomfly_skein K 1 c i)
  simpa only [ev, one_mul, inv_inv, map_sub, map_mul, homflySpecialization_T,
    homflySpecialization_C, eval₂_T, zpow_one, zpow_neg_one, mul_one, mul_neg, a, q,
    Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_inv_eq_inv_val, zpow_natCast,
    zpow_neg] using hsk

/-- **Multiplicativity of the reduced HOMFLY polynomial under connected sum**:
$P_K(\beta_1 \# \beta_2) = P_K(\beta_1) \cdot P_K(\beta_2)$. -/
@[simp]
theorem reducedHomfly_connectedSum (K : Type*) [Field K] (β₁ β₂ : MarkovBraid) :
    (β₁.connectedSum β₂).reducedHomfly K = β₁.reducedHomfly K * β₂.reducedHomfly K := by
  apply homflySpecialization_jointly_injective K; funext N
  change homflySpecialization K (N + 1) ((β₁.connectedSum β₂).reducedHomfly K) =
    homflySpecialization K (N + 1) (β₁.reducedHomfly K * β₂.reducedHomfly K)
  rw [map_mul, homflySpecialization_reducedHomfly_eq_heckeTrace,
    homflySpecialization_reducedHomfly_eq_heckeTrace,
    homflySpecialization_reducedHomfly_eq_heckeTrace]
  exact heckeTrace_connectedSum (isMarkovTrace_ocneanuTrace _) _ _ β₁ β₂

/-- Connected-sum formula for the unreduced HOMFLY polynomial:
$\widetilde{P}_K(\beta_1 \# \beta_2) = \widetilde{P}_K(\beta_1) \cdot P_K(\beta_2)$. -/
theorem homfly_connectedSum (K : Type*) [Field K] (β₁ β₂ : MarkovBraid) :
    (β₁.connectedSum β₂).homfly K = β₁.homfly K * β₂.reducedHomfly K := by
  rw [← homflyUnknot_mul_reducedHomfly, reducedHomfly_connectedSum, ← mul_assoc,
    homflyUnknot_mul_reducedHomfly]

/-- **Multiplicativity of the reduced HOMFLY polynomial under disjoint union**:
$P_K(\beta_1 \sqcup \beta_2) = \delta_{\mathrm{H}}(K) \cdot P_K(\beta_1) \cdot P_K(\beta_2)$. -/
@[simp]
theorem reducedHomfly_disjointUnion (K : Type*) [Field K] (β₁ β₂ : MarkovBraid) :
    (β₁.disjointUnion β₂).reducedHomfly K =
      homflyUnknot K * β₁.reducedHomfly K * β₂.reducedHomfly K := by
  apply homflySpecialization_jointly_injective K; funext N
  change homflySpecialization K (N + 1) ((β₁.disjointUnion β₂).reducedHomfly K) =
    homflySpecialization K (N + 1) (homflyUnknot K * β₁.reducedHomfly K * β₂.reducedHomfly K)
  rw [map_mul, map_mul, homflySpecialization_homflyUnknot,
    homflySpecialization_reducedHomfly_eq_heckeTrace,
    homflySpecialization_reducedHomfly_eq_heckeTrace,
    homflySpecialization_reducedHomfly_eq_heckeTrace]
  exact heckeTrace_disjointUnion (isMarkovTrace_ocneanuTrace _) _ _ β₁ β₂

/-- **Multiplicativity of the unreduced HOMFLY polynomial under disjoint union**:
$\widetilde{P}_K(\beta_1 \sqcup \beta_2) =
\widetilde{P}_K(\beta_1) \cdot \widetilde{P}_K(\beta_2)$. -/
@[simp]
theorem homfly_disjointUnion (K : Type*) [Field K] (β₁ β₂ : MarkovBraid) :
    (β₁.disjointUnion β₂).homfly K = β₁.homfly K * β₂.homfly K := by
  rw [← homflyUnknot_mul_reducedHomfly, reducedHomfly_disjointUnion,
    ← homflyUnknot_mul_reducedHomfly K β₁, ← homflyUnknot_mul_reducedHomfly K β₂]; ring

private theorem conwayPolynomial_connectedSum_aux (K : Type*) [Field K] [CharZero K]
    (β₁ β₂ : MarkovBraid) :
    (β₁.connectedSum β₂).conwayPolynomial = β₁.conwayPolynomial * β₂.conwayPolynomial := by
  let s : (RatFunc K)ˣ := (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
  let z : (RatFunc K)ˣ :=
    Units.mk0 (RatFunc.X - RatFunc.X⁻¹) (transcendental_ratFunc_X_sub_inv K).ne_zero
  have hz : (z : RatFunc K) = ((s⁻¹ : (RatFunc K)ˣ) : RatFunc K) - (s : RatFunc K) := by
    simp [s, z]
  have heval (γ : MarkovBraid) :
      Polynomial.eval₂ (Int.castRingHom (RatFunc K)) (z : RatFunc K) γ.conwayPolynomial =
        eval₂ (eval₂ (algebraMap K (RatFunc K)) z) 1 (γ.reducedHomfly K) := by
    rw [hz, ← normalizedBurauAlexander_eq_eval₂_conwayPolynomial γ s,
      ← eval₂_reducedHomfly_eq_normalizedBurauAlexander γ (algebraMap K (RatFunc K)) s z hz]
  let p : ℤ[X] := (β₁.connectedSum β₂).conwayPolynomial - β₁.conwayPolynomial * β₂.conwayPolynomial
  have hdiff : Polynomial.eval₂ (Int.castRingHom (RatFunc K)) (z : RatFunc K) p = 0 := by
    simp only [p, Polynomial.eval₂_sub, Polynomial.eval₂_mul, heval, reducedHomfly_connectedSum,
      map_mul, sub_self]
  rw [Subsingleton.elim (Int.castRingHom (RatFunc K))
    ((algebraMap K (RatFunc K)).comp (Int.castRingHom K)), ← Polynomial.eval₂_map,
    ← Polynomial.aeval_def] at hdiff
  have h0 : p.map (Int.castRingHom K) = 0 := (transcendental_iff_injective.mp
    (transcendental_ratFunc_X_sub_inv K)) (hdiff.trans (map_zero _).symm)
  exact sub_eq_zero.mp (Polynomial.map_injective _ Int.cast_injective
    (h0.trans (Polynomial.map_zero _).symm))

/-- **Multiplicativity of the Seifert-matrix Conway polynomial under connected sum**:
$\nabla(\beta_1 \# \beta_2) = \nabla(\beta_1) \cdot \nabla(\beta_2)$. -/
@[simp]
theorem conwayPolynomial_connectedSum (β₁ β₂ : MarkovBraid) :
    (β₁.connectedSum β₂).conwayPolynomial = β₁.conwayPolynomial * β₂.conwayPolynomial :=
  conwayPolynomial_connectedSum_aux ℚ β₁ β₂

end Multiplicativity

section ClassicalValues

/-- Reduced HOMFLY polynomial of the right-handed trefoil `twoStrand 3`:
$P_K(\beta_2(3)) = a^{-2} z^2 + 2 a^{-2} - a^{-4}$. -/
@[simp]
theorem reducedHomfly_twoStrand_three (K : Type*) [Field K] :
    (twoStrand 3).reducedHomfly K = T (-2) * C (T 2) + 2 * T (-2) - T (-4) := by
  rw [twoStrand_def, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast,
    reducedHomfly_sigma_pow_three]

/-- Reduced HOMFLY polynomial of the left-handed trefoil `twoStrand (-3)`:
$P_K(\beta_2(-3)) = a^2 z^2 + 2 a^2 - a^4$. -/
@[simp]
theorem reducedHomfly_twoStrand_neg_three (K : Type*) [Field K] :
    (twoStrand (-3)).reducedHomfly K = T 2 * C (T 2) + 2 * T 2 - T 4 := by
  rw [← mirror_twoStrand, reducedHomfly_mirror, reducedHomfly_twoStrand_three]
  simp only [map_sub, map_add, map_mul, map_ofNat, homflyMirrorEquiv_T, homflyMirrorEquiv_C_T]
  norm_num

/-- Reduced HOMFLY polynomial of the granny knot `grannyKnot = twoStrand 3 # twoStrand 3`:
$P_K(G) = (a^{-2} z^2 + 2 a^{-2} - a^{-4})^2$. -/
@[simp]
theorem reducedHomfly_grannyKnot (K : Type*) [Field K] :
    grannyKnot.reducedHomfly K = (T (-2) * C (T 2) + 2 * T (-2) - T (-4)) ^ 2 := by
  rw [grannyKnot_def, reducedHomfly_connectedSum, reducedHomfly_twoStrand_three, sq]

/-- Reduced HOMFLY polynomial of the square knot `squareKnot = twoStrand 3 # twoStrand (-3)`:
$P_K(S) = (a^{-2} z^2 + 2 a^{-2} - a^{-4})(a^2 z^2 + 2 a^2 - a^4)$. -/
@[simp]
theorem reducedHomfly_squareKnot (K : Type*) [Field K] :
    squareKnot.reducedHomfly K =
      (T (-2) * C (T 2) + 2 * T (-2) - T (-4)) * (T 2 * C (T 2) + 2 * T 2 - T 4) := by
  rw [squareKnot_def, reducedHomfly_connectedSum, reducedHomfly_twoStrand_three,
    reducedHomfly_twoStrand_neg_three]

/-- Reduced HOMFLY polynomial of the three-strand figure-eight braid
`figureEightBraid = ⟨2, σ₀ σ₁⁻¹ σ₀ σ₁⁻¹⟩`:
$P_K(4_1) = a^2 + a^{-2} - z^2 - 1$. -/
@[simp]
theorem reducedHomfly_figureEightBraid (K : Type*) [Field K] :
    figureEightBraid.reducedHomfly K = T 2 + T (-2) - C (T 2) - 1 := by
  have hsk := reducedHomfly_skein K (sigma (n := 3) 0) (sigma 0 * (sigma 1)⁻¹) 1
  have hs : strandIncl (sigma (n := 2) 0) = sigma (n := 3) 0 := strandIncl_sigma 0
  have hl : sigma (n := 3) (Fin.last 1) = sigma 1 := rfl
  have hpos_eq : sigma (n := 3) 0 * sigma 1 * (sigma 0 * (sigma 1)⁻¹) =
      sigma 1 * (strandIncl (sigma (n := 2) 0) * sigma (Fin.last 1)) * (sigma 1)⁻¹ := by
    rw [hs, hl]
    calc sigma (n := 3) 0 * sigma 1 * (sigma 0 * (sigma 1)⁻¹)
        = (sigma 0 * sigma 1 * sigma 0) * (sigma 1)⁻¹ := by group
      _ = (sigma 1 * sigma 0 * sigma 1) * (sigma 1)⁻¹ := by rw [sigma_braid (Or.inl rfl)]
      _ = sigma 1 * (sigma 0 * sigma 1) * (sigma 1)⁻¹ := by group
  have hpos : reducedHomfly K ⟨2, sigma (n := 3) 0 * sigma 1 * (sigma 0 * (sigma 1)⁻¹)⟩ = 1 := by
    rw [hpos_eq, ((IsMarkovMove.conj _ _).markovEquiv.trans
      (IsMarkovMove.stabilize _).markovEquiv).reducedHomfly_eq K, reducedHomfly_sigma]
  have hneg : reducedHomfly K ⟨2, sigma (n := 3) 0 * (sigma 1)⁻¹ * (sigma 0 * (sigma 1)⁻¹)⟩ =
      figureEightBraid.reducedHomfly K := by rw [figureEightBraid_def]; congr 1; group
  have hzero : reducedHomfly K ⟨2, sigma (n := 3) 0 * (sigma 0 * (sigma 1)⁻¹)⟩ =
      T (-1) * C (T 1) + T (-2) * homflyUnknot K := by
    have hzero_eq : sigma (n := 3) 0 * (sigma 0 * (sigma 1)⁻¹) =
        strandIncl (sigma (n := 2) 0 ^ 2) * (sigma (Fin.last 1))⁻¹ := by
      rw [map_pow, hs, hl, sq, mul_assoc]
    rw [hzero_eq, (IsMarkovMove.stabilizeInv _).markovEquiv.reducedHomfly_eq K,
      reducedHomfly_sigma_pow_two]
  rw [hpos, hneg, hzero, homflyUnknot_def] at hsk
  have hz : (C (T 1) : LaurentPolynomial (LaurentPolynomial K)) * C (T (-1)) = 1 := by
    rw [← map_mul, ← T_add]; norm_num
  have hz₂ : (C (T 1) : LaurentPolynomial (LaurentPolynomial K)) * C (T 1) = C (T 2) := by
    rw [← map_mul, ← T_add]; norm_num
  apply mul_left_cancel₀ (isUnit_T (R := LaurentPolynomial K) (-1)).ne_zero
  simp only [mul_add, mul_sub, sub_mul, mul_one, ← mul_assoc, ← T_add] at hsk ⊢
  norm_num at hsk ⊢
  linear_combination -hsk - T (-1) * hz₂ - (T (-1) - T (-3)) * hz

/-- Reduced HOMFLY polynomial of the figure-eight braid in the presentation
$(2, (\sigma_0^{-1} \sigma_1)^2)$:
$P_K(2, (\sigma_0^{-1} \sigma_1)^2) = a^2 + a^{-2} - z^2 - 1$. -/
theorem reducedHomfly_sigma_inv_mul_sigma_sq (K : Type*) [Field K] :
    reducedHomfly K ⟨2, ((BraidGroup.sigma 0)⁻¹ * BraidGroup.sigma 1) ^ 2⟩ =
      T 2 + T (-2) - C (T 2) - 1 := by
  have hmir : (⟨2, ((sigma (n := 3) 0)⁻¹ * sigma 1) ^ 2⟩ : MarkovBraid) =
      figureEightBraid.mirror := by rw [figureEightBraid_def, mirror_mk]; simp [sq, mul_assoc]
  rw [hmir, ((isAmphicheiral_iff figureEightBraid).mp
    isAmphicheiral_figureEightBraid).symm.reducedHomfly_eq K, reducedHomfly_figureEightBraid]

end ClassicalValues

end MarkovBraid

end PaperLib
