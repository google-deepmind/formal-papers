module

public import Mathlib.Data.Nat.Totient

import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm

/-!
# Coprime Direct-Product Splitting and Euler Totient Lower Bound on Automorphism Groups

Coprime direct-product splitting of automorphism groups for arbitrary finite groups and the
universal Euler totient lower bound $\varphi(|G|) \le |\mathrm{Aut}(G)|$ for finite abelian
groups (both additive and multiplicative), proved via primary decomposition and an explicit
upper-triangular automorphism injection on finite abelian $p$-groups.

## Main declarations

- **Coprime direct-product splitting**: `MulAut.prodMulEquivOfCoprime`,
  `MulAut.prodMulEquivOfCoprime_apply_fst`, `MulAut.prodMulEquivOfCoprime_apply_snd`,
  `MulAut.prodMulEquivOfCoprime_symm_apply`, `MulAut.card_prod_of_coprime`,
  `AddAut.prodAddEquivOfCoprime`, `AddAut.prodAddEquivOfCoprime_apply_fst`,
  `AddAut.prodAddEquivOfCoprime_apply_snd`, `AddAut.prodAddEquivOfCoprime_symm_apply`,
  `AddAut.card_prod_of_coprime`.
- **Upper-triangular $p$-group automorphism injection**: `AddCommGroup.piZModPrimePowUpperAut`,
  `AddCommGroup.piZModPrimePowUpperAut_apply_max`,
  `AddCommGroup.piZModPrimePowUpperAut_apply_ne`,
  `AddCommGroup.piZModPrimePowUpperAut_injective`,
  `AddCommGroup.prod_totient_mul_prod_erase_le_card_addAut_pi_zmod_prime_pow`,
  `AddCommGroup.totient_card_le_card_addAut_pi_zmod_prime_pow`.
- **Universal Euler totient lower bound**: `AddCommGroup.totient_card_le_card_addAut`,
  `CommGroup.totient_card_le_card_mulAut`.
- **Sharpness and strict separation witnesses**: `IsAddCyclic.card_addAut`,
  `AddCommGroup.card_addAut_zmod_four`, `AddCommGroup.totient_card_zmod_four`,
  `AddCommGroup.card_addAut_zmod_two_prod_zmod_two`,
  `AddCommGroup.totient_card_lt_card_addAut_zmod_two_prod_zmod_two`.
-/

public section

/-! ### 1. Coprime direct-product splitting of automorphism groups -/

section CoprimeProdSplitting

private lemma mulAut_prod_snd_eq_one {G H : Type*} [Group G] [Group H]
    (h : Nat.Coprime (Nat.card G) (Nat.card H)) (e : MulAut (G × H)) (g : G) :
    (e (g, (1 : H))).2 = 1 := by
  have hdvdG : orderOf (e (g, (1 : H))).2 ∣ Nat.card G := by
    have h1 : orderOf (e (g, (1 : H))).2 ∣ orderOf (e (g, (1 : H))) := orderOf_snd_dvd_orderOf
    have h2 : orderOf (e (g, (1 : H))) ∣ orderOf (g, (1 : H)) := orderOf_map_dvd e.toMonoidHom _
    have h3 : orderOf (g, (1 : H)) ∣ orderOf g :=
      orderOf_dvd_of_pow_eq_one (by ext <;> simp [pow_orderOf_eq_one])
    exact h1.trans (h2.trans (h3.trans (orderOf_dvd_natCard g)))
  have hdvdH : orderOf (e (g, (1 : H))).2 ∣ Nat.card H := orderOf_dvd_natCard _
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes h hdvdG hdvdH)

private lemma mulAut_prod_fst_eq_one {G H : Type*} [Group G] [Group H]
    (h : Nat.Coprime (Nat.card G) (Nat.card H)) (e : MulAut (G × H)) (y : H) :
    (e ((1 : G), y)).1 = 1 := by
  have hdvdH : orderOf (e ((1 : G), y)).1 ∣ Nat.card H := by
    have h1 : orderOf (e ((1 : G), y)).1 ∣ orderOf (e ((1 : G), y)) := orderOf_fst_dvd_orderOf
    have h2 : orderOf (e ((1 : G), y)) ∣ orderOf ((1 : G), y) := orderOf_map_dvd e.toMonoidHom _
    have h3 : orderOf ((1 : G), y) ∣ orderOf y :=
      orderOf_dvd_of_pow_eq_one (by ext <;> simp [pow_orderOf_eq_one])
    exact h1.trans (h2.trans (h3.trans (orderOf_dvd_natCard y)))
  have hdvdG : orderOf (e ((1 : G), y)).1 ∣ Nat.card G := orderOf_dvd_natCard _
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes h hdvdG hdvdH)

private lemma mulAut_prod_eq_pair {G H : Type*} [Group G] [Group H]
    (h : Nat.Coprime (Nat.card G) (Nat.card H)) (e : MulAut (G × H)) (g : G) (y : H) :
    e (g, y) = ((e (g, 1)).1, (e (1, y)).2) := by
  have hmul : (g, y) = (g, (1 : H)) * ((1 : G), y) := by ext <;> simp
  rw [hmul, map_mul]
  ext
  · simp [mulAut_prod_fst_eq_one h e y]
  · simp [mulAut_prod_snd_eq_one h e g]

namespace MulAut

variable {G H : Type*} [Group G] [Group H]

/-- **Coprime direct-product splitting for multiplicative automorphism groups**: if two groups
$G$ and $H$ have coprime natural cardinalities (in particular, finite groups of coprime order),
then $\mathrm{Aut}(G \times H) \simeq_* \mathrm{Aut}(G) \times \mathrm{Aut}(H)$, sending $e$ to
its restrictions on $G \times \{1\}$ and $\{1\} \times H$. -/
def prodMulEquivOfCoprime (h : Nat.Coprime (Nat.card G) (Nat.card H)) :
    MulAut (G × H) ≃* MulAut G × MulAut H where
  toFun e :=
    ( { toFun := fun g ↦ (e (g, 1)).1
        invFun := fun g ↦ (e.symm (g, 1)).1
        left_inv := fun g ↦ by
          have h1 : (e (g, (1 : H))) = ((e (g, 1)).1, 1) :=
            Prod.ext rfl (mulAut_prod_snd_eq_one h e g)
          have h2 := congrArg (fun p : G × H ↦ (e.symm p).1) h1
          simpa using h2.symm
        right_inv := fun g ↦ by
          have h1 : (e.symm (g, (1 : H))) = ((e.symm (g, 1)).1, 1) :=
            Prod.ext rfl (mulAut_prod_snd_eq_one h e.symm g)
          have h2 := congrArg (fun p : G × H ↦ (e p).1) h1
          simpa using h2.symm
        map_mul' := fun g₁ g₂ ↦ by
          have : (g₁ * g₂, (1 : H)) = (g₁, 1) * (g₂, 1) := by ext <;> simp
          rw [this, map_mul]; rfl },
      { toFun := fun y ↦ (e (1, y)).2
        invFun := fun y ↦ (e.symm (1, y)).2
        left_inv := fun y ↦ by
          have h1 : (e ((1 : G), y)) = (1, (e (1, y)).2) :=
            Prod.ext (mulAut_prod_fst_eq_one h e y) rfl
          have h2 := congrArg (fun p : G × H ↦ (e.symm p).2) h1
          simpa using h2.symm
        right_inv := fun y ↦ by
          have h1 : (e.symm ((1 : G), y)) = (1, (e.symm (1, y)).2) :=
            Prod.ext (mulAut_prod_fst_eq_one h e.symm y) rfl
          have h2 := congrArg (fun p : G × H ↦ (e p).2) h1
          simpa using h2.symm
        map_mul' := fun y₁ y₂ ↦ by
          have : ((1 : G), y₁ * y₂) = (1, y₁) * (1, y₂) := by ext <;> simp
          rw [this, map_mul]; rfl } )
  invFun p := MulEquiv.prodCongr p.1 p.2
  left_inv e := by
    ext ⟨g, y⟩
    · exact (congrArg Prod.fst (mulAut_prod_eq_pair h e g y)).symm
    · exact (congrArg Prod.snd (mulAut_prod_eq_pair h e g y)).symm
  right_inv p := by
    ext x <;> simp [MulEquiv.prodCongr]
  map_mul' e₁ e₂ := by
    apply Prod.ext
    · ext g
      have h2 : e₂ (g, (1 : H)) = ((e₂ (g, 1)).1, 1) :=
        Prod.ext rfl (mulAut_prod_snd_eq_one h e₂ g)
      change (e₁ (e₂ (g, 1))).1 = (e₁ ((e₂ (g, 1)).1, 1)).1
      rw [h2]
    · ext y
      have h2 : e₂ ((1 : G), y) = (1, (e₂ (1, y)).2) :=
        Prod.ext (mulAut_prod_fst_eq_one h e₂ y) rfl
      change (e₁ (e₂ (1, y))).2 = (e₁ (1, (e₂ (1, y)).2)).2
      rw [h2]

/-- First-factor evaluation of `MulAut.prodMulEquivOfCoprime`. -/
@[simp]
theorem prodMulEquivOfCoprime_apply_fst (h : Nat.Coprime (Nat.card G) (Nat.card H))
    (e : MulAut (G × H)) (g : G) :
    (prodMulEquivOfCoprime h e).1 g = (e (g, 1)).1 := (rfl)

/-- Second-factor evaluation of `MulAut.prodMulEquivOfCoprime`. -/
@[simp]
theorem prodMulEquivOfCoprime_apply_snd (h : Nat.Coprime (Nat.card G) (Nat.card H))
    (e : MulAut (G × H)) (y : H) :
    (prodMulEquivOfCoprime h e).2 y = (e (1, y)).2 := (rfl)

/-- Inverse evaluation of `MulAut.prodMulEquivOfCoprime`. -/
@[simp]
theorem prodMulEquivOfCoprime_symm_apply (h : Nat.Coprime (Nat.card G) (Nat.card H))
    (p : MulAut G × MulAut H) (x : G × H) :
    (prodMulEquivOfCoprime h).symm p x = (p.1 x.1, p.2 x.2) := (rfl)

/-- Multiplicativity of automorphism group cardinality on coprime direct products of groups. -/
theorem card_prod_of_coprime (h : Nat.Coprime (Nat.card G) (Nat.card H)) :
    Nat.card (MulAut (G × H)) = Nat.card (MulAut G) * Nat.card (MulAut H) := by
  rw [Nat.card_congr (prodMulEquivOfCoprime h).toEquiv, Nat.card_prod]

end MulAut

namespace AddAut

variable {A B : Type*} [AddGroup A] [AddGroup B]

private lemma addAut_prod_snd_eq_zero (h : Nat.Coprime (Nat.card A) (Nat.card B))
    (e : AddAut (A × B)) (a : A) : (e (a, (0 : B))).2 = 0 := by
  have hdvdA : addOrderOf (e (a, (0 : B))).2 ∣ Nat.card A := by
    have h1 : addOrderOf (e (a, (0 : B))).2 ∣ addOrderOf (e (a, (0 : B))) :=
      addOrderOf_snd_dvd_addOrderOf
    have h2 : addOrderOf (e (a, (0 : B))) ∣ addOrderOf (a, (0 : B)) :=
      addOrderOf_map_dvd e.toAddMonoidHom _
    have h3 : addOrderOf (a, (0 : B)) ∣ addOrderOf a :=
      addOrderOf_dvd_of_nsmul_eq_zero (by ext <;> simp [addOrderOf_nsmul_eq_zero])
    exact h1.trans (h2.trans (h3.trans (addOrderOf_dvd_natCard a)))
  have hdvdB : addOrderOf (e (a, (0 : B))).2 ∣ Nat.card B := addOrderOf_dvd_natCard _
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes h hdvdA hdvdB)

private lemma addAut_prod_fst_eq_zero (h : Nat.Coprime (Nat.card A) (Nat.card B))
    (e : AddAut (A × B)) (b : B) : (e ((0 : A), b)).1 = 0 := by
  have hdvdB : addOrderOf (e ((0 : A), b)).1 ∣ Nat.card B := by
    have h1 : addOrderOf (e ((0 : A), b)).1 ∣ addOrderOf (e ((0 : A), b)) :=
      addOrderOf_fst_dvd_addOrderOf
    have h2 : addOrderOf (e ((0 : A), b)) ∣ addOrderOf ((0 : A), b) :=
      addOrderOf_map_dvd e.toAddMonoidHom _
    have h3 : addOrderOf ((0 : A), b) ∣ addOrderOf b :=
      addOrderOf_dvd_of_nsmul_eq_zero (by ext <;> simp [addOrderOf_nsmul_eq_zero])
    exact h1.trans (h2.trans (h3.trans (addOrderOf_dvd_natCard b)))
  have hdvdA : addOrderOf (e ((0 : A), b)).1 ∣ Nat.card A := addOrderOf_dvd_natCard _
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes h hdvdA hdvdB)

private lemma addAut_prod_eq_pair (h : Nat.Coprime (Nat.card A) (Nat.card B))
    (e : AddAut (A × B)) (a : A) (b : B) :
    e (a, b) = ((e (a, 0)).1, (e (0, b)).2) := by
  have hadd : (a, b) = (a, (0 : B)) + ((0 : A), b) := by ext <;> simp
  rw [hadd, map_add]
  ext
  · simp [addAut_prod_fst_eq_zero h e b]
  · simp [addAut_prod_snd_eq_zero h e a]

/-- **Coprime direct-product splitting for additive automorphism groups**: if two additive groups
$A$ and $B$ have coprime natural cardinalities (in particular, finite additive groups of coprime
order), then $\mathrm{AddAut}(A \times B) \simeq_+ \mathrm{AddAut}(A) \times \mathrm{AddAut}(B)$
(with the canonical additive group structure on `AddAut`), sending $e$ to its restrictions on
$A \times \{0\}$ and $\{0\} \times B$. -/
def prodAddEquivOfCoprime (h : Nat.Coprime (Nat.card A) (Nat.card B)) :
    AddAut (A × B) ≃+ AddAut A × AddAut B where
  toFun e :=
    ( { toFun := fun a ↦ (e (a, 0)).1
        invFun := fun a ↦ (e.symm (a, 0)).1
        left_inv := fun a ↦ by
          have h1 : (e (a, (0 : B))) = ((e (a, 0)).1, 0) :=
            Prod.ext rfl (addAut_prod_snd_eq_zero h e a)
          have h2 := congrArg (fun p : A × B ↦ (e.symm p).1) h1
          simpa using h2.symm
        right_inv := fun a ↦ by
          have h1 : (e.symm (a, (0 : B))) = ((e.symm (a, 0)).1, 0) :=
            Prod.ext rfl (addAut_prod_snd_eq_zero h e.symm a)
          have h2 := congrArg (fun p : A × B ↦ (e p).1) h1
          simpa using h2.symm
        map_add' := fun a₁ a₂ ↦ by
          have : (a₁ + a₂, (0 : B)) = (a₁, 0) + (a₂, 0) := by ext <;> simp
          rw [this, map_add]; rfl },
      { toFun := fun b ↦ (e (0, b)).2
        invFun := fun b ↦ (e.symm (0, b)).2
        left_inv := fun b ↦ by
          have h1 : (e ((0 : A), b)) = (0, (e (0, b)).2) :=
            Prod.ext (addAut_prod_fst_eq_zero h e b) rfl
          have h2 := congrArg (fun p : A × B ↦ (e.symm p).2) h1
          simpa using h2.symm
        right_inv := fun b ↦ by
          have h1 : (e.symm ((0 : A), b)) = (0, (e.symm (0, b)).2) :=
            Prod.ext (addAut_prod_fst_eq_zero h e.symm b) rfl
          have h2 := congrArg (fun p : A × B ↦ (e p).2) h1
          simpa using h2.symm
        map_add' := fun b₁ b₂ ↦ by
          have : ((0 : A), b₁ + b₂) = (0, b₁) + (0, b₂) := by ext <;> simp
          rw [this, map_add]; rfl } )
  invFun p := AddEquiv.prodCongr p.1 p.2
  left_inv e := by
    ext ⟨a, b⟩
    · exact (congrArg Prod.fst (addAut_prod_eq_pair h e a b)).symm
    · exact (congrArg Prod.snd (addAut_prod_eq_pair h e a b)).symm
  right_inv p := by
    ext x <;> simp [AddEquiv.prodCongr]
  map_add' e₁ e₂ := by
    apply Prod.ext
    · ext a
      have h2 : e₂ (a, (0 : B)) = ((e₂ (a, 0)).1, 0) :=
        Prod.ext rfl (addAut_prod_snd_eq_zero h e₂ a)
      change (e₁ (e₂ (a, 0))).1 = (e₁ ((e₂ (a, 0)).1, 0)).1
      rw [h2]
    · ext b
      have h2 : e₂ ((0 : A), b) = (0, (e₂ (0, b)).2) :=
        Prod.ext (addAut_prod_fst_eq_zero h e₂ b) rfl
      change (e₁ (e₂ (0, b))).2 = (e₁ (0, (e₂ (0, b)).2)).2
      rw [h2]

/-- First-factor evaluation of `AddAut.prodAddEquivOfCoprime`. -/
@[simp]
theorem prodAddEquivOfCoprime_apply_fst (h : Nat.Coprime (Nat.card A) (Nat.card B))
    (e : AddAut (A × B)) (a : A) :
    (prodAddEquivOfCoprime h e).1 a = (e (a, 0)).1 := (rfl)

/-- Second-factor evaluation of `AddAut.prodAddEquivOfCoprime`. -/
@[simp]
theorem prodAddEquivOfCoprime_apply_snd (h : Nat.Coprime (Nat.card A) (Nat.card B))
    (e : AddAut (A × B)) (b : B) :
    (prodAddEquivOfCoprime h e).2 b = (e (0, b)).2 := (rfl)

/-- Inverse evaluation of `AddAut.prodAddEquivOfCoprime`. -/
@[simp]
theorem prodAddEquivOfCoprime_symm_apply (h : Nat.Coprime (Nat.card A) (Nat.card B))
    (p : AddAut A × AddAut B) (x : A × B) :
    (prodAddEquivOfCoprime h).symm p x = (p.1 x.1, p.2 x.2) := (rfl)

/-- Multiplicativity of additive automorphism group cardinality on coprime direct products of
additive groups. -/
theorem card_prod_of_coprime (h : Nat.Coprime (Nat.card A) (Nat.card B)) :
    Nat.card (AddAut (A × B)) = Nat.card (AddAut A) * Nat.card (AddAut B) := by
  rw [Nat.card_congr (prodAddEquivOfCoprime h).toEquiv, Nat.card_prod]

end AddAut

end CoprimeProdSplitting

/-! ### 2. Upper-triangular automorphism injection on finite abelian $p$-groups -/

namespace AddCommGroup

section PGroupUpperAut

private def piZModPrimePowUpperHom {p m : ℕ} {e : Fin (m + 1) → ℕ} {i₀ : Fin (m + 1)}
    (hmax : ∀ i, e i ≤ e i₀)
    (u : ∀ i, (ZMod (p ^ e i))ˣ)
    (c : ∀ i, i ≠ i₀ → ZMod (p ^ e i)) :
    (∀ i, ZMod (p ^ e i)) →+ (∀ i, ZMod (p ^ e i)) where
  toFun x i :=
    if hi : i = i₀ then
      (u i : ZMod (p ^ e i)) * x i
    else
      (u i : ZMod (p ^ e i)) * x i +
        c i hi * ZMod.castHom (Nat.pow_dvd_pow p (hmax i)) (ZMod (p ^ e i)) (x i₀)
  map_zero' := by
    ext i
    split_ifs <;> simp
  map_add' x y := by
    ext i
    by_cases hi : i = i₀
    · simp only [hi, ↓reduceDIte, Pi.add_apply, mul_add]
    · simp only [hi, ↓reduceDIte, Pi.add_apply, map_add, mul_add]
      ring

private lemma piZModPrimePowUpperHom_injective {p m : ℕ} {e : Fin (m + 1) → ℕ} {i₀ : Fin (m + 1)}
    (hmax : ∀ i, e i ≤ e i₀)
    (u : ∀ i, (ZMod (p ^ e i))ˣ)
    (c : ∀ i, i ≠ i₀ → ZMod (p ^ e i)) :
    Function.Injective (piZModPrimePowUpperHom hmax u c) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hx0 : x i₀ = 0 := by
    have h0 := congrFun hx i₀
    simp only [piZModPrimePowUpperHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ↓reduceDIte,
      Pi.zero_apply] at h0
    have hmul := congrArg (fun z : ZMod (p ^ e i₀) ↦ ((u i₀)⁻¹ : ZMod (p ^ e i₀)) * z) h0
    simpa [← mul_assoc] using hmul
  ext i
  by_cases hi : i = i₀
  · subst hi; exact hx0
  · have hi' := congrFun hx i
    simp only [piZModPrimePowUpperHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hi, ↓reduceDIte, hx0,
      map_zero, mul_zero, add_zero, Pi.zero_apply] at hi'
    have hmul := congrArg (fun z : ZMod (p ^ e i) ↦ ((u i)⁻¹ : ZMod (p ^ e i)) * z) hi'
    simpa [← mul_assoc] using hmul

/-- **Upper-triangular last-column automorphism of a finite abelian $p$-group**: given a prime $p$,
exponents $e : \mathrm{Fin}(m + 1) \to \mathbb{N}$ maximized at $i_0$, units $u_i \in
(\mathbb{Z}/p^{e_i}\mathbb{Z})^\times$, and column entries $c_i \in \mathbb{Z}/p^{e_i}\mathbb{Z}$
($i \neq i_0$), this constructs the additive automorphism sending
$x \mapsto (u_i x_i + c_i \bar{x}_{i_0})$ at $i \neq i_0$ and $x_{i_0} \mapsto u_{i_0} x_{i_0}$
at $i_0$. -/
noncomputable def piZModPrimePowUpperAut {p m : ℕ} (hp : p.Prime) {e : Fin (m + 1) → ℕ}
    {i₀ : Fin (m + 1)} (hmax : ∀ i, e i ≤ e i₀)
    (u : ∀ i, (ZMod (p ^ e i))ˣ) (c : ∀ i, i ≠ i₀ → ZMod (p ^ e i)) :
    AddAut (∀ i, ZMod (p ^ e i)) :=
  have : ∀ i, NeZero (p ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) hp.ne_zero⟩
  AddEquiv.ofBijective (piZModPrimePowUpperHom hmax u c)
    (Finite.injective_iff_bijective.mp (piZModPrimePowUpperHom_injective hmax u c))

/-- Evaluation of `piZModPrimePowUpperAut` at the maximal-exponent coordinate $i_0$. -/
@[simp]
theorem piZModPrimePowUpperAut_apply_max {p m : ℕ} (hp : p.Prime) {e : Fin (m + 1) → ℕ}
    {i₀ : Fin (m + 1)} (hmax : ∀ i, e i ≤ e i₀)
    (u : ∀ i, (ZMod (p ^ e i))ˣ) (c : ∀ i, i ≠ i₀ → ZMod (p ^ e i))
    (x : ∀ i, ZMod (p ^ e i)) :
    piZModPrimePowUpperAut hp hmax u c x i₀ = (u i₀ : ZMod (p ^ e i₀)) * x i₀ := by
  simp [piZModPrimePowUpperAut, piZModPrimePowUpperHom]

/-- Evaluation of `piZModPrimePowUpperAut` at any coordinate $i \neq i_0$. -/
@[simp]
theorem piZModPrimePowUpperAut_apply_ne {p m : ℕ} (hp : p.Prime) {e : Fin (m + 1) → ℕ}
    {i₀ : Fin (m + 1)} (hmax : ∀ i, e i ≤ e i₀)
    (u : ∀ i, (ZMod (p ^ e i))ˣ) (c : ∀ i, i ≠ i₀ → ZMod (p ^ e i))
    (x : ∀ i, ZMod (p ^ e i)) {i : Fin (m + 1)} (hi : i ≠ i₀) :
    piZModPrimePowUpperAut hp hmax u c x i =
      (u i : ZMod (p ^ e i)) * x i +
        c i hi * ZMod.castHom (Nat.pow_dvd_pow p (hmax i)) (ZMod (p ^ e i)) (x i₀) := by
  simp [piZModPrimePowUpperAut, piZModPrimePowUpperHom, hi]

/-- The parameterization `(u, c) ↦ piZModPrimePowUpperAut hp hmax u c` is injective. -/
theorem piZModPrimePowUpperAut_injective {p m : ℕ} (hp : p.Prime) {e : Fin (m + 1) → ℕ}
    {i₀ : Fin (m + 1)} (hmax : ∀ i, e i ≤ e i₀) :
    Function.Injective (fun uc : (∀ i, (ZMod (p ^ e i))ˣ) × (∀ i, i ≠ i₀ → ZMod (p ^ e i)) ↦
      piZModPrimePowUpperAut hp hmax uc.1 uc.2) := by
  rintro ⟨u₁, c₁⟩ ⟨u₂, c₂⟩ h
  have hu : u₁ = u₂ := by
    ext i
    by_cases hi : i = i₀
    · subst hi
      have h0 := congrArg (fun f : AddAut (∀ j, ZMod (p ^ e j)) ↦ f (Pi.single i 1) i) h
      simpa using h0
    · have hi' := congrArg (fun f : AddAut (∀ j, ZMod (p ^ e j)) ↦ f (Pi.single i 1) i) h
      simp only [piZModPrimePowUpperAut_apply_ne hp hmax _ _ _ hi, Pi.single_eq_same,
        Pi.single_eq_of_ne (Ne.symm hi), map_zero, mul_zero, add_zero, mul_one] at hi'
      exact hi'
  have hc : c₁ = c₂ := by
    funext i hi
    have hi' := congrArg (fun f : AddAut (∀ j, ZMod (p ^ e j)) ↦ f (Pi.single i₀ 1) i) h
    simp only [piZModPrimePowUpperAut_apply_ne hp hmax _ _ _ hi, Pi.single_eq_of_ne hi,
      Pi.single_eq_same, map_one, mul_zero, zero_add, mul_one] at hi'
    exact hi'
  exact Prod.ext hu hc

/-- Cardinality lower bound from the upper-triangular automorphism injection on
$\prod_{i : \mathrm{Fin}(m+1)} \mathbb{Z}/p^{e_i}\mathbb{Z}$. -/
theorem prod_totient_mul_prod_erase_le_card_addAut_pi_zmod_prime_pow {p m : ℕ} (hp : p.Prime)
    {e : Fin (m + 1) → ℕ} {i₀ : Fin (m + 1)} (hmax : ∀ i, e i ≤ e i₀) :
    (∏ i : Fin (m + 1), Nat.totient (p ^ e i)) * (∏ i ∈ Finset.univ.erase i₀, p ^ e i) ≤
      Nat.card (AddAut (∀ i, ZMod (p ^ e i))) := by
  have : ∀ i, NeZero (p ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) hp.ne_zero⟩
  let Dom := (∀ i, (ZMod (p ^ e i))ˣ) × (∀ i, i ≠ i₀ → ZMod (p ^ e i))
  have hle : Nat.card Dom ≤ Nat.card (AddAut (∀ i, ZMod (p ^ e i))) :=
    Nat.card_le_card_of_injective _ (piZModPrimePowUpperAut_injective hp hmax)
  have hdom1 : Nat.card (∀ i, (ZMod (p ^ e i))ˣ) = ∏ i : Fin (m + 1), Nat.totient (p ^ e i) := by
    rw [Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hdom2 : Nat.card (∀ i, i ≠ i₀ → ZMod (p ^ e i)) = ∏ i ∈ Finset.univ.erase i₀, p ^ e i := by
    let eSub : (∀ i, i ≠ i₀ → ZMod (p ^ e i)) ≃
        (∀ i : {i : Fin (m + 1) // i ≠ i₀}, ZMod (p ^ e i.val)) :=
      { toFun := fun f i ↦ f i.val i.property
        invFun := fun g i hi ↦ g ⟨i, hi⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eSub, Nat.card_pi]
    calc (∏ i : {i : Fin (m + 1) // i ≠ i₀}, Nat.card (ZMod (p ^ e i.val)))
        = ∏ i : {i : Fin (m + 1) // i ≠ i₀}, p ^ e i.val :=
            Finset.prod_congr rfl fun i _ ↦ Nat.card_zmod (p ^ e i.val)
      _ = ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≠ i₀), p ^ e i :=
            (Finset.prod_subtype (Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≠ i₀))
              (by simp) (fun i ↦ p ^ e i)).symm
      _ = ∏ i ∈ Finset.univ.erase i₀, p ^ e i := by
            congr 1; ext i; simp [Finset.mem_erase]
  rw [show Nat.card Dom = Nat.card (∀ i, (ZMod (p ^ e i))ˣ) *
      Nat.card (∀ i, i ≠ i₀ → ZMod (p ^ e i)) from Nat.card_prod _ _, hdom1, hdom2] at hle
  exact hle

private lemma totient_pow_sum_le_prod_totient_mul_prod_erase {p m : ℕ} (hp : p.Prime)
    {e : Fin (m + 1) → ℕ} (hpos : ∀ i, 1 ≤ e i) (i₀ : Fin (m + 1)) :
    Nat.totient (p ^ ∑ i : Fin (m + 1), e i) ≤
      (∏ i : Fin (m + 1), Nat.totient (p ^ e i)) * (∏ i ∈ Finset.univ.erase i₀, p ^ e i) := by
  have hsum_pos : 0 < ∑ i : Fin (m + 1), e i :=
    lt_of_lt_of_le (hpos i₀) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  rw [Nat.totient_prime_pow hp hsum_pos]
  have hprod_tot : ∏ i : Fin (m + 1), Nat.totient (p ^ e i) =
      p ^ (∑ i : Fin (m + 1), (e i - 1)) * (p - 1) ^ (m + 1) := by
    calc ∏ i : Fin (m + 1), Nat.totient (p ^ e i)
        = ∏ i : Fin (m + 1), (p ^ (e i - 1) * (p - 1)) :=
            Finset.prod_congr rfl fun i _ ↦ Nat.totient_prime_pow hp (hpos i)
      _ = (∏ i : Fin (m + 1), p ^ (e i - 1)) * (∏ _i : Fin (m + 1), (p - 1)) :=
            Finset.prod_mul_distrib
      _ = p ^ (∑ i : Fin (m + 1), (e i - 1)) * (p - 1) ^ (m + 1) := by
            rw [Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod_erase : ∏ i ∈ Finset.univ.erase i₀, p ^ e i =
      p ^ (∑ i ∈ Finset.univ.erase i₀, e i) := Finset.prod_pow_eq_pow_sum _ _ _
  rw [hprod_tot, hprod_erase]
  have hexp_le : (∑ i : Fin (m + 1), e i) - 1 ≤
      (∑ i : Fin (m + 1), (e i - 1)) + ∑ i ∈ Finset.univ.erase i₀, e i := by
    have hsplit : ∑ i : Fin (m + 1), (e i - 1) + (m + 1) = ∑ i : Fin (m + 1), e i := by
      have : ∑ i : Fin (m + 1), ((e i - 1) + 1) = ∑ i : Fin (m + 1), e i :=
        Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hpos i)
      simpa [Finset.sum_add_distrib] using this
    have herase : m ≤ ∑ i ∈ Finset.univ.erase i₀, e i := by
      calc m = ∑ _i ∈ Finset.univ.erase i₀, 1 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Nat.add_sub_cancel]
        _ ≤ ∑ i ∈ Finset.univ.erase i₀, e i := Finset.sum_le_sum fun i _ ↦ hpos i
    omega
  have hp_pow : p ^ ((∑ i : Fin (m + 1), e i) - 1) ≤
      p ^ ((∑ i : Fin (m + 1), (e i - 1)) + ∑ i ∈ Finset.univ.erase i₀, e i) :=
    Nat.pow_le_pow_right hp.pos hexp_le
  have hpm1 : p - 1 ≤ (p - 1) ^ (m + 1) := by
    have h1 : 1 ≤ p - 1 := Nat.sub_pos_of_lt hp.one_lt
    calc p - 1 = (p - 1) ^ 1 := (pow_one _).symm
      _ ≤ (p - 1) ^ (m + 1) := Nat.pow_le_pow_right h1 (Nat.succ_le_succ (Nat.zero_le m))
  calc p ^ ((∑ i : Fin (m + 1), e i) - 1) * (p - 1)
      ≤ p ^ ((∑ i : Fin (m + 1), (e i - 1)) + ∑ i ∈ Finset.univ.erase i₀, e i) *
          (p - 1) ^ (m + 1) := Nat.mul_le_mul hp_pow hpm1
    _ = p ^ (∑ i : Fin (m + 1), (e i - 1)) * (p - 1) ^ (m + 1) *
          p ^ (∑ i ∈ Finset.univ.erase i₀, e i) := by rw [pow_add]; ring

/-- Euler totient lower bound on the automorphism group of any finite product of nontrivial
cyclic $p$-groups $\prod_{i : \mathrm{Fin}\,k} \mathbb{Z}/p^{e_i}\mathbb{Z}$. -/
theorem totient_card_le_card_addAut_pi_zmod_prime_pow {p k : ℕ} (hp : p.Prime)
    {e : Fin k → ℕ} (hpos : ∀ i, 1 ≤ e i) :
    Nat.totient (Nat.card (∀ i : Fin k, ZMod (p ^ e i))) ≤
      Nat.card (AddAut (∀ i : Fin k, ZMod (p ^ e i))) := by
  have : ∀ i, NeZero (p ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) hp.ne_zero⟩
  cases k with
  | zero =>
    have hcard : Nat.card (∀ i : Fin 0, ZMod (p ^ e i)) = 1 := by simp
    rw [hcard, Nat.totient_one]
    exact Nat.card_pos
  | succ m =>
    obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ e Finset.univ_nonempty
    have hmax' : ∀ i, e i ≤ e i₀ := fun i ↦ hmax i (Finset.mem_univ i)
    have hcard : Nat.card (∀ i : Fin (m + 1), ZMod (p ^ e i)) = p ^ ∑ i : Fin (m + 1), e i := by
      rw [Nat.card_pi]
      calc (∏ i : Fin (m + 1), Nat.card (ZMod (p ^ e i)))
          = ∏ i : Fin (m + 1), p ^ e i := Finset.prod_congr rfl fun i _ ↦ Nat.card_zmod _
        _ = p ^ ∑ i : Fin (m + 1), e i := Finset.prod_pow_eq_pow_sum _ _ _
    rw [hcard]
    exact (totient_pow_sum_le_prod_totient_mul_prod_erase hp hpos i₀).trans
      (prod_totient_mul_prod_erase_le_card_addAut_pi_zmod_prime_pow hp hmax')

end PGroupUpperAut

/-! ### 3. Universal Euler totient lower bound for finite abelian groups -/

section MainBounds

private lemma totient_card_le_card_addAut_primaryComponent {A : Type*} [AddCommGroup A] [Finite A]
    {p : ℕ} (hp : p.Prime) :
    Nat.totient (Nat.card (primaryComponent A p)) ≤
      Nat.card (AddAut (primaryComponent A p)) := by
  classical
  obtain ⟨ι, q, e, hι_fin, hq, he, ⟨iso⟩⟩ :=
    exists_pi_zmod_prime_pow_pos_addEquiv (primaryComponent A p)
  let _ := Fintype.ofFinite ι
  have hqp : ∀ i : ι, q i = p := fun i ↦ by
    have : NeZero (q i ^ e i) := ⟨pow_ne_zero (e i) (hq i).ne_zero⟩
    have hdvd : q i ∣ Nat.card (primaryComponent A p) := by
      have hcard : Nat.card (primaryComponent A p) = ∏ j : ι, q j ^ e j := by
        rw [Nat.card_congr iso.toEquiv, Nat.card_pi]
        exact Finset.prod_congr rfl fun j _ ↦ Nat.card_zmod _
      rw [hcard]
      exact (dvd_pow_self (q i) (he i).ne').trans
        (Finset.dvd_prod_of_mem (fun j ↦ q j ^ e j) (Finset.mem_univ i))
    rw [TauCeti.AddCommGroup.natCard_primaryComponent A hp] at hdvd
    exact (Nat.prime_dvd_prime_iff_eq (hq i) hp).mp ((hq i).dvd_of_dvd_pow hdvd)
  let equivFin : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let e' : Fin (Fintype.card ι) → ℕ := fun j ↦ e (equivFin.symm j)
  let reidx : (∀ i : ι, ZMod (p ^ e i)) ≃+ ∀ j : Fin (Fintype.card ι), ZMod (p ^ e' j) :=
    (RingEquiv.piCongrLeft' (fun i : ι ↦ ZMod (p ^ e i)) equivFin).toAddEquiv
  let iso' : primaryComponent A p ≃+ ∀ j : Fin (Fintype.card ι), ZMod (p ^ e' j) :=
    iso.trans <|
      (AddEquiv.piCongrRight fun i ↦
        (ZMod.ringEquivCongr (by rw [hqp i])).toAddEquiv).trans reidx
  rw [Nat.card_congr iso'.toEquiv, Nat.card_congr (AddAut.congr iso').toEquiv]
  exact totient_card_le_card_addAut_pi_zmod_prime_pow hp (fun j ↦ he (equivFin.symm j))

private lemma totient_card_le_card_addAut_pi_of_pairwise_coprime {ι : Type*} [Finite ι]
    (B : ι → Type*) [∀ i, AddCommGroup (B i)] [∀ i, Finite (B i)]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (B i)) (Nat.card (B j)))
    (hbound : ∀ i, Nat.totient (Nat.card (B i)) ≤ Nat.card (AddAut (B i))) :
    Nat.totient (Nat.card (∀ i, B i)) ≤ Nat.card (AddAut (∀ i, B i)) := by
  classical
  let _ := Fintype.ofFinite ι
  have hfinset : ∀ s : Finset ι,
      Nat.totient (Nat.card (∀ i : s, B i.val)) ≤ Nat.card (AddAut (∀ i : s, B i.val)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 : Nat.card (∀ i : (∅ : Finset ι), B i.val) = 1 := by simp
      rw [h1, Nat.totient_one]
      exact Nat.card_pos
    | @insert a s ha ih =>
      let split : (∀ i : (insert a s : Finset ι), B i.val) ≃+ B a × (∀ i : s, B i.val) :=
        { toFun := fun f ↦ (f ⟨a, Finset.mem_insert_self a s⟩,
            fun j ↦ f ⟨j.val, Finset.mem_insert_of_mem j.property⟩)
          invFun := fun p i ↦
            if hi : i.val = a then cast (congrArg B hi.symm) p.1
            else p.2 ⟨i.val, (Finset.mem_insert.mp i.property).resolve_left hi⟩
          left_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ by
            dsimp only
            split_ifs with hia
            · subst hia; rfl
            · rfl
          right_inv := fun ⟨x, g⟩ ↦ Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by
            have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
            simp [hja])
          map_add' := fun _ _ ↦ rfl }
      have hcop_as : Nat.Coprime (Nat.card (B a)) (Nat.card (∀ i : s, B i.val)) := by
        rw [Nat.card_pi]
        exact Nat.Coprime.prod_right fun j _ ↦
          hcop (fun h ↦ ha (h ▸ j.property))
      rw [Nat.card_congr split.toEquiv, Nat.card_congr (AddAut.congr split).toEquiv,
        Nat.card_prod, Nat.totient_mul hcop_as, AddAut.card_prod_of_coprime hcop_as]
      exact Nat.mul_le_mul (hbound a) ih
  let full : (∀ i : ι, B i) ≃+ (∀ i : (Finset.univ : Finset ι), B i.val) :=
    { toFun := fun f i ↦ f i.val
      invFun := fun g i ↦ g ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  rw [Nat.card_congr full.toEquiv, Nat.card_congr (AddAut.congr full).toEquiv]
  exact hfinset Finset.univ

/-- **Universal Euler totient lower bound for finite additive abelian groups**: for every finite
additive commutative group $A$, $\varphi(|A|) \le |\mathrm{AddAut}(A)|$. -/
theorem totient_card_le_card_addAut {A : Type*} [AddCommGroup A] [Finite A] :
    Nat.totient (Nat.card A) ≤ Nat.card (AddAut A) := by
  let decomp := TauCeti.AddCommGroup.primaryDecomposition A
  rw [Nat.card_congr decomp.symm.toEquiv, Nat.card_congr (AddAut.congr decomp.symm).toEquiv]
  refine totient_card_le_card_addAut_pi_of_pairwise_coprime
    (fun p : (Nat.card A).primeFactors ↦ primaryComponent A p.val) ?_ ?_
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ hpq
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hq' := Nat.prime_of_mem_primeFactors hq
    rw [TauCeti.AddCommGroup.natCard_primaryComponent A hp',
      TauCeti.AddCommGroup.natCard_primaryComponent A hq']
    exact ((Nat.coprime_primes hp' hq').mpr (by simpa using hpq)).pow _ _
  · intro p
    exact totient_card_le_card_addAut_primaryComponent (Nat.prime_of_mem_primeFactors p.property)

end MainBounds

end AddCommGroup

namespace CommGroup

/-- **Universal Euler totient lower bound for finite multiplicative abelian groups**: for every
finite commutative group $G$, $\varphi(|G|) \le |\mathrm{MulAut}(G)|$. -/
theorem totient_card_le_card_mulAut {G : Type*} [CommGroup G] [Finite G] :
    Nat.totient (Nat.card G) ≤ Nat.card (MulAut G) := by
  have hcard : Nat.card G = Nat.card (Additive G) := Nat.card_congr Additive.ofMul
  have haut : Nat.card (MulAut G) = Nat.card (AddAut (Additive G)) :=
    Nat.card_congr ((AddAutAdditive G).toEquiv.trans Additive.toMul).symm
  rw [hcard, haut]
  exact AddCommGroup.totient_card_le_card_addAut

end CommGroup

/-! ### 4. Sharpness on cyclic groups and strict separation on `ZMod 2 × ZMod 2` -/

section SharpnessAndWitnesses

namespace IsAddCyclic

/-- **Exact automorphism order of a finite cyclic additive group**: for every finite cyclic
additive group $A$, $|\mathrm{AddAut}(A)| = \varphi(|A|)$, showing that the lower bound
`AddCommGroup.totient_card_le_card_addAut` is sharp on all cyclic groups. -/
theorem card_addAut (A : Type*) [AddGroup A] [Finite A] [h : IsAddCyclic A] :
    Nat.card (AddAut A) = Nat.totient (Nat.card A) := by
  have : IsCyclic (Multiplicative A) := isCyclic_multiplicative_iff.mpr h
  have h1 : Nat.card (AddAut A) = Nat.card (MulAut (Multiplicative A)) :=
    Nat.card_congr (Multiplicative.ofAdd.trans (MulAutMultiplicative A).symm.toEquiv)
  have h2 : Nat.card A = Nat.card (Multiplicative A) := Nat.card_congr Multiplicative.ofAdd
  rw [h1, h2]
  exact IsCyclic.card_mulAut (Multiplicative A)

end IsAddCyclic

namespace AddCommGroup

/-- Exact automorphism group cardinality $|\mathrm{AddAut}(\mathbb{Z}/4\mathbb{Z})| = 2$. -/
theorem card_addAut_zmod_four : Nat.card (AddAut (ZMod 4)) = 2 := by
  rw [IsAddCyclic.card_addAut (ZMod 4), Nat.card_zmod]
  decide

/-- Euler totient at $|\mathbb{Z}/4\mathbb{Z}| = 4$ equals $2$, realizing equality in
`totient_card_le_card_addAut` on a nontrivial cyclic group. -/
theorem totient_card_zmod_four : Nat.totient (Nat.card (ZMod 4)) = 2 := by
  rw [Nat.card_zmod]
  decide

private lemma zmod_two_prod_linear_add (v₁ v₂ x y : ZMod 2 × ZMod 2) :
    ((x.1 + y.1) * v₁.1 + (x.2 + y.2) * v₂.1, (x.1 + y.1) * v₁.2 + (x.2 + y.2) * v₂.2) =
      (x.1 * v₁.1 + x.2 * v₂.1, x.1 * v₁.2 + x.2 * v₂.2) +
        (y.1 * v₁.1 + y.2 * v₂.1, y.1 * v₁.2 + y.2 * v₂.2) := by
  ext
  · change (x.1 + y.1) * v₁.1 + (x.2 + y.2) * v₂.1 =
      (x.1 * v₁.1 + x.2 * v₂.1) + (y.1 * v₁.1 + y.2 * v₂.1)
    ring
  · change (x.1 + y.1) * v₁.2 + (x.2 + y.2) * v₂.2 =
      (x.1 * v₁.2 + x.2 * v₂.2) + (y.1 * v₁.2 + y.2 * v₂.2)
    ring

private lemma zmod_two_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod_two_prod_linear_inj {v₁ v₂ : ZMod 2 × ZMod 2}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hne : v₁ ≠ v₂) :
    Function.Injective (fun x : ZMod 2 × ZMod 2 ↦
      (x.1 * v₁.1 + x.2 * v₂.1, x.1 * v₁.2 + x.2 * v₂.2)) := by
  intro x y hxy
  have h1 : (x.1 - y.1) * v₁.1 + (x.2 - y.2) * v₂.1 = 0 := by
    have hf : x.1 * v₁.1 + x.2 * v₂.1 = y.1 * v₁.1 + y.2 * v₂.1 := congrArg Prod.fst hxy
    calc (x.1 - y.1) * v₁.1 + (x.2 - y.2) * v₂.1
        = (x.1 * v₁.1 + x.2 * v₂.1) - (y.1 * v₁.1 + y.2 * v₂.1) := by ring
      _ = 0 := sub_eq_zero.mpr hf
  have h2 : (x.1 - y.1) * v₁.2 + (x.2 - y.2) * v₂.2 = 0 := by
    have hs : x.1 * v₁.2 + x.2 * v₂.2 = y.1 * v₁.2 + y.2 * v₂.2 := congrArg Prod.snd hxy
    calc (x.1 - y.1) * v₁.2 + (x.2 - y.2) * v₂.2
        = (x.1 * v₁.2 + x.2 * v₂.2) - (y.1 * v₁.2 + y.2 * v₂.2) := by ring
      _ = 0 := sub_eq_zero.mpr hs
  have hz : x.1 - y.1 = 0 ∧ x.2 - y.2 = 0 := by
    rcases zmod_two_eq_zero_or_one (x.1 - y.1) with ha | ha <;>
      rcases zmod_two_eq_zero_or_one (x.2 - y.2) with hb | hb
    · exact ⟨ha, hb⟩
    · rw [ha, hb] at h1 h2
      simp only [zero_mul, one_mul, zero_add] at h1 h2
      exact absurd (Prod.ext h1 h2) hv₂
    · rw [ha, hb] at h1 h2
      simp only [zero_mul, one_mul, add_zero] at h1 h2
      exact absurd (Prod.ext h1 h2) hv₁
    · rw [ha, hb] at h1 h2
      simp only [one_mul] at h1 h2
      have hchar : ∀ z : ZMod 2, z + z = 0 := by decide
      have heq : v₁ = v₂ := by
        ext
        · have h1' := congrArg (· + v₂.1) h1
          rw [add_assoc, hchar, add_zero, zero_add] at h1'
          exact h1'
        · have h2' := congrArg (· + v₂.2) h2
          rw [add_assoc, hchar, add_zero, zero_add] at h2'
          exact h2'
      exact absurd heq hne
  exact Prod.ext (sub_eq_zero.mp hz.1) (sub_eq_zero.mp hz.2)

/-- Exact automorphism group cardinality of the Klein four-group
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ equals $6$. -/
theorem card_addAut_zmod_two_prod_zmod_two :
    Nat.card (AddAut (ZMod 2 × ZMod 2)) = 6 := by
  let V := ZMod 2 × ZMod 2
  let basis : {p : V × V // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2} ≃ AddAut V :=
    { toFun := fun ⟨⟨v₁, v₂⟩, hv₁, hv₂, hne⟩ ↦
        let f : V →+ V :=
          { toFun := fun x ↦ (x.1 * v₁.1 + x.2 * v₂.1, x.1 * v₁.2 + x.2 * v₂.2)
            map_zero' := by ext <;> simp
            map_add' := fun x y ↦ zmod_two_prod_linear_add v₁ v₂ x y }
        AddEquiv.ofBijective f
          (Finite.injective_iff_bijective.mp (zmod_two_prod_linear_inj hv₁ hv₂ hne))
      invFun := fun e ↦
        ⟨(e (1, 0), e (0, 1)),
          fun h ↦ absurd (e.injective (h.trans (map_zero e).symm)) (by decide),
          fun h ↦ absurd (e.injective (h.trans (map_zero e).symm)) (by decide),
          fun h ↦ absurd (e.injective h) (by decide)⟩
      left_inv := fun ⟨⟨v₁, v₂⟩, _, _, _⟩ ↦ by
        apply Subtype.ext
        ext <;> simp [AddEquiv.ofBijective_apply]
      right_inv := fun e ↦ by
        ext ⟨a, b⟩
        · rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
            rcases zmod_two_eq_zero_or_one b with rfl | rfl
          · simp [AddEquiv.ofBijective_apply, show ((0 : ZMod 2), (0 : ZMod 2)) = 0 from rfl]
          · simp [AddEquiv.ofBijective_apply]
          · simp [AddEquiv.ofBijective_apply]
          · have hpair : ((1 : ZMod 2), (1 : ZMod 2)) = (1, 0) + (0, 1) := by ext <;> simp
            simp only [AddEquiv.ofBijective_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_mul]
            rw [hpair, map_add]; rfl
        · rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
            rcases zmod_two_eq_zero_or_one b with rfl | rfl
          · simp [AddEquiv.ofBijective_apply, show ((0 : ZMod 2), (0 : ZMod 2)) = 0 from rfl]
          · simp [AddEquiv.ofBijective_apply]
          · simp [AddEquiv.ofBijective_apply]
          · have hpair : ((1 : ZMod 2), (1 : ZMod 2)) = (1, 0) + (0, 1) := by ext <;> simp
            simp only [AddEquiv.ofBijective_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_mul]
            rw [hpair, map_add]; rfl }
  rw [← Nat.card_congr basis, Nat.card_eq_fintype_card]
  decide

/-- **Strict separation witness**: on the nontrivial non-cyclic group
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$, $\varphi(4) = 2 < 6 =
|\mathrm{AddAut}(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z})|$. -/
theorem totient_card_lt_card_addAut_zmod_two_prod_zmod_two :
    Nat.totient (Nat.card (ZMod 2 × ZMod 2)) < Nat.card (AddAut (ZMod 2 × ZMod 2)) := by
  rw [card_addAut_zmod_two_prod_zmod_two, Nat.card_prod, Nat.card_zmod]
  decide

end AddCommGroup

end SharpnessAndWitnesses
