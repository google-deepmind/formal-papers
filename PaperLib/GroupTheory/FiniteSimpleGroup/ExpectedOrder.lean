module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Elementary
import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Sporadic.Mathieu.Eleven

/-!
# Expected Group Orders on the Classification Index of Finite Simple Groups

This module formalizes the exact expected group order table on `TauCeti.CFSGIndex` across the
cyclic, alternating, Lie-type, and sporadic families, together with its divisibility, composite
evenness, unconditional carrier-cardinality, and sporadic order-injectivity properties:
1. **Sporadic expected orders (`TauCeti.SporadicName.expectedOrder`)**: the $26$ prime
   factorizations of $N(s)$ from $N(M_{11}) = 7{,}920$ to the Monster order $N(\mathrm{M})$,
   divisibility by $8$, compositeness, and injectivity (`SporadicName.expectedOrder_injective`),
   giving non-isomorphism across distinct sporadic orders and against prime-order cyclic groups.
2. **Chevalley and center orders (`TauCeti.LieTypeIndex.centerOrder`,
   `TauCeti.LieTypeIndex.chevalleyOrder`, `TauCeti.ValidLieTypeIndex.expectedOrder`)**: the $17$
   Chevalley order polynomials $U(d)$ and center-order divisors $z(d)$, clamping-free
   $\mathbb{Z}$-cast product identities on twisted families, exact integer divisibility
   $z(d) \mid U(d)$ on every valid Lie-type index, and composite evenness $N(d) \ge 60$,
   $2 \mid N(d)$.
3. **Full classification order table and cyclic selector (`TauCeti.CFSGIndex.expectedOrder`,
   `TauCeti.CFSGIndex.IsCyclicFamily`)**: uniform positivity $0 < N(i)$, composite evenness
   $N(i) \ge 60$ and $2 \mid N(i)$ outside the cyclic family, and unconditional `Nat.card`
   agreement on all cyclic indices, all alternating indices ($n \ge 5$), and $M_{11}$.

## Main declarations

- `TauCeti.SporadicName.expectedOrder`, `TauCeti.SporadicName.expectedOrder_injective`,
  `TauCeti.SporadicName.seven_thousand_nine_hundred_twenty_le_expectedOrder`,
  `TauCeti.SporadicName.eight_dvd_expectedOrder`, `TauCeti.SporadicName.even_expectedOrder`,
  `TauCeti.SporadicName.not_prime_expectedOrder`,
  `TauCeti.SporadicName.isEmpty_mulEquiv_of_natCard_eq_expectedOrder`,
  `TauCeti.SporadicName.isEmpty_mulEquiv_cyclic_of_natCard_eq_expectedOrder`.
- `TauCeti.LieTypeIndex.centerOrder`, `TauCeti.LieTypeIndex.chevalleyOrder`,
  `TauCeti.LieTypeIndex.intCast_chevalleyOrder_twistedA`,
  `TauCeti.LieTypeIndex.intCast_chevalleyOrder_twistedE6`,
  `TauCeti.ValidLieTypeIndex.centerOrder`, `TauCeti.ValidLieTypeIndex.chevalleyOrder`,
  `TauCeti.ValidLieTypeIndex.expectedOrder`, `TauCeti.ValidLieTypeIndex.centerOrder_pos`,
  `TauCeti.ValidLieTypeIndex.centerOrder_dvd_chevalleyOrder`,
  `TauCeti.ValidLieTypeIndex.centerOrder_mul_expectedOrder`,
  `TauCeti.ValidLieTypeIndex.intCast_centerOrder_dvd_chevalleyOrder`.
- `TauCeti.CFSGIndex.expectedOrder`, `TauCeti.CFSGIndex.IsCyclicFamily`,
  `TauCeti.CFSGIndex.sixty_le_expectedOrder_of_not_isCyclicFamily`,
  `TauCeti.CFSGIndex.even_expectedOrder_of_not_isCyclicFamily`,
  `TauCeti.CFSGIndex.expectedOrder_pos`,
  `TauCeti.CFSGIndex.not_prime_expectedOrder_of_not_isCyclicFamily`,
  `TauCeti.CFSGIndex.natCard_group_eq_expectedOrder_cyclic`,
  `TauCeti.CFSGIndex.natCard_group_eq_expectedOrder_alternating`,
  `TauCeti.CFSGIndex.natCard_group_eq_expectedOrder_M11`.
-/

@[expose] public section

namespace TauCeti

namespace SporadicName

/-- Exact expected order $N(s)$ of each of the twenty-six sporadic simple groups, recorded via its
prime factorization. -/
def expectedOrder : SporadicName → ℕ
  | .M11 => 2 ^ 4 * 3 ^ 2 * 5 * 11 | .M12 => 2 ^ 6 * 3 ^ 3 * 5 * 11
  | .M22 => 2 ^ 7 * 3 ^ 2 * 5 * 7 * 11 | .M23 => 2 ^ 7 * 3 ^ 2 * 5 * 7 * 11 * 23
  | .M24 => 2 ^ 10 * 3 ^ 3 * 5 * 7 * 11 * 23 | .J1 => 2 ^ 3 * 3 * 5 * 7 * 11 * 19
  | .J2 => 2 ^ 7 * 3 ^ 3 * 5 ^ 2 * 7 | .J3 => 2 ^ 7 * 3 ^ 5 * 5 * 17 * 19
  | .J4 => 2 ^ 21 * 3 ^ 3 * 5 * 7 * 11 ^ 3 * 23 * 29 * 31 * 37 * 43
  | .HS => 2 ^ 9 * 3 ^ 2 * 5 ^ 3 * 7 * 11 | .McL => 2 ^ 7 * 3 ^ 6 * 5 ^ 3 * 7 * 11
  | .He => 2 ^ 10 * 3 ^ 3 * 5 ^ 2 * 7 ^ 3 * 17 | .Ru => 2 ^ 14 * 3 ^ 3 * 5 ^ 3 * 7 * 13 * 29
  | .Suz => 2 ^ 13 * 3 ^ 7 * 5 ^ 2 * 7 * 11 * 13
  | .ONan => 2 ^ 9 * 3 ^ 4 * 5 * 7 ^ 3 * 11 * 19 * 31
  | .Co1 => 2 ^ 21 * 3 ^ 9 * 5 ^ 4 * 7 ^ 2 * 11 * 13 * 23
  | .Co2 => 2 ^ 18 * 3 ^ 6 * 5 ^ 3 * 7 * 11 * 23 | .Co3 => 2 ^ 10 * 3 ^ 7 * 5 ^ 3 * 7 * 11 * 23
  | .Fi22 => 2 ^ 17 * 3 ^ 9 * 5 ^ 2 * 7 * 11 * 13
  | .Fi23 => 2 ^ 18 * 3 ^ 13 * 5 ^ 2 * 7 * 11 * 13 * 17 * 23
  | .Fi24Prime => 2 ^ 21 * 3 ^ 16 * 5 ^ 2 * 7 ^ 3 * 11 * 13 * 17 * 23 * 29
  | .HN => 2 ^ 14 * 3 ^ 6 * 5 ^ 6 * 7 * 11 * 19
  | .Ly => 2 ^ 8 * 3 ^ 7 * 5 ^ 6 * 7 * 11 * 31 * 37 * 67
  | .Th => 2 ^ 15 * 3 ^ 10 * 5 ^ 3 * 7 ^ 2 * 13 * 19 * 31
  | .B => 2 ^ 41 * 3 ^ 13 * 5 ^ 6 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 47
  | .M => 2 ^ 46 * 3 ^ 20 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 * 19 * 23 * 29 * 31 * 41 * 47 *
      59 * 71

/-- Definitional equality unfolding `TauCeti.SporadicName.expectedOrder`. -/
theorem expectedOrder_def (s : SporadicName) :
    s.expectedOrder =
      match s with
      | .M11 => 2 ^ 4 * 3 ^ 2 * 5 * 11 | .M12 => 2 ^ 6 * 3 ^ 3 * 5 * 11
      | .M22 => 2 ^ 7 * 3 ^ 2 * 5 * 7 * 11 | .M23 => 2 ^ 7 * 3 ^ 2 * 5 * 7 * 11 * 23
      | .M24 => 2 ^ 10 * 3 ^ 3 * 5 * 7 * 11 * 23 | .J1 => 2 ^ 3 * 3 * 5 * 7 * 11 * 19
      | .J2 => 2 ^ 7 * 3 ^ 3 * 5 ^ 2 * 7 | .J3 => 2 ^ 7 * 3 ^ 5 * 5 * 17 * 19
      | .J4 => 2 ^ 21 * 3 ^ 3 * 5 * 7 * 11 ^ 3 * 23 * 29 * 31 * 37 * 43
      | .HS => 2 ^ 9 * 3 ^ 2 * 5 ^ 3 * 7 * 11 | .McL => 2 ^ 7 * 3 ^ 6 * 5 ^ 3 * 7 * 11
      | .He => 2 ^ 10 * 3 ^ 3 * 5 ^ 2 * 7 ^ 3 * 17 | .Ru => 2 ^ 14 * 3 ^ 3 * 5 ^ 3 * 7 * 13 * 29
      | .Suz => 2 ^ 13 * 3 ^ 7 * 5 ^ 2 * 7 * 11 * 13
      | .ONan => 2 ^ 9 * 3 ^ 4 * 5 * 7 ^ 3 * 11 * 19 * 31
      | .Co1 => 2 ^ 21 * 3 ^ 9 * 5 ^ 4 * 7 ^ 2 * 11 * 13 * 23
      | .Co2 => 2 ^ 18 * 3 ^ 6 * 5 ^ 3 * 7 * 11 * 23
      | .Co3 => 2 ^ 10 * 3 ^ 7 * 5 ^ 3 * 7 * 11 * 23
      | .Fi22 => 2 ^ 17 * 3 ^ 9 * 5 ^ 2 * 7 * 11 * 13
      | .Fi23 => 2 ^ 18 * 3 ^ 13 * 5 ^ 2 * 7 * 11 * 13 * 17 * 23
      | .Fi24Prime => 2 ^ 21 * 3 ^ 16 * 5 ^ 2 * 7 ^ 3 * 11 * 13 * 17 * 23 * 29
      | .HN => 2 ^ 14 * 3 ^ 6 * 5 ^ 6 * 7 * 11 * 19
      | .Ly => 2 ^ 8 * 3 ^ 7 * 5 ^ 6 * 7 * 11 * 31 * 37 * 67
      | .Th => 2 ^ 15 * 3 ^ 10 * 5 ^ 3 * 7 ^ 2 * 13 * 19 * 31
      | .B => 2 ^ 41 * 3 ^ 13 * 5 ^ 6 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 47
      | .M => 2 ^ 46 * 3 ^ 20 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 * 19 * 23 * 29 * 31 * 41 *
          47 * 59 * 71 := rfl

/-- Expected order of the Mathieu group $M_{11}$. -/
@[simp, grind =] theorem expectedOrder_M11 : M11.expectedOrder = 2 ^ 4 * 3 ^ 2 * 5 * 11 := rfl

/-- Expected order of the Mathieu group $M_{12}$. -/
@[simp, grind =] theorem expectedOrder_M12 : M12.expectedOrder = 2 ^ 6 * 3 ^ 3 * 5 * 11 := rfl

/-- Expected order of the Mathieu group $M_{22}$. -/
@[simp, grind =] theorem expectedOrder_M22 : M22.expectedOrder = 2 ^ 7 * 3 ^ 2 * 5 * 7 * 11 := rfl

/-- Expected order of the Mathieu group $M_{23}$. -/
@[simp, grind =] theorem expectedOrder_M23 :
    M23.expectedOrder = 2 ^ 7 * 3 ^ 2 * 5 * 7 * 11 * 23 := rfl

/-- Expected order of the Mathieu group $M_{24}$. -/
@[simp, grind =] theorem expectedOrder_M24 :
    M24.expectedOrder = 2 ^ 10 * 3 ^ 3 * 5 * 7 * 11 * 23 := rfl

/-- Expected order of the Janko group $J_1$. -/
@[simp, grind =] theorem expectedOrder_J1 : J1.expectedOrder = 2 ^ 3 * 3 * 5 * 7 * 11 * 19 := rfl

/-- Expected order of the Hall–Janko group $J_2$. -/
@[simp, grind =] theorem expectedOrder_J2 : J2.expectedOrder = 2 ^ 7 * 3 ^ 3 * 5 ^ 2 * 7 := rfl

/-- Expected order of the Higman–Janko–McKay group $J_3$. -/
@[simp, grind =] theorem expectedOrder_J3 : J3.expectedOrder = 2 ^ 7 * 3 ^ 5 * 5 * 17 * 19 := rfl

/-- Expected order of the Janko group $J_4$. -/
@[simp, grind =] theorem expectedOrder_J4 :
    J4.expectedOrder = 2 ^ 21 * 3 ^ 3 * 5 * 7 * 11 ^ 3 * 23 * 29 * 31 * 37 * 43 := rfl

/-- Expected order of the Higman–Sims group $\mathrm{HS}$. -/
@[simp, grind =] theorem expectedOrder_HS : HS.expectedOrder = 2 ^ 9 * 3 ^ 2 * 5 ^ 3 * 7 * 11 := rfl

/-- Expected order of the McLaughlin group $\mathrm{McL}$. -/
@[simp, grind =] theorem expectedOrder_McL :
    McL.expectedOrder = 2 ^ 7 * 3 ^ 6 * 5 ^ 3 * 7 * 11 := rfl

/-- Expected order of the Held group $\mathrm{He}$. -/
@[simp, grind =] theorem expectedOrder_He :
    He.expectedOrder = 2 ^ 10 * 3 ^ 3 * 5 ^ 2 * 7 ^ 3 * 17 := rfl

/-- Expected order of the Rudvalis group $\mathrm{Ru}$. -/
@[simp, grind =] theorem expectedOrder_Ru :
    Ru.expectedOrder = 2 ^ 14 * 3 ^ 3 * 5 ^ 3 * 7 * 13 * 29 := rfl

/-- Expected order of the Suzuki sporadic group $\mathrm{Suz}$. -/
@[simp, grind =] theorem expectedOrder_Suz :
    Suz.expectedOrder = 2 ^ 13 * 3 ^ 7 * 5 ^ 2 * 7 * 11 * 13 := rfl

/-- Expected order of the O'Nan group $\mathrm{O'N}$. -/
@[simp, grind =] theorem expectedOrder_ONan :
    ONan.expectedOrder = 2 ^ 9 * 3 ^ 4 * 5 * 7 ^ 3 * 11 * 19 * 31 := rfl

/-- Expected order of the Conway group $\mathrm{Co}_1$. -/
@[simp, grind =] theorem expectedOrder_Co1 :
    Co1.expectedOrder = 2 ^ 21 * 3 ^ 9 * 5 ^ 4 * 7 ^ 2 * 11 * 13 * 23 := rfl

/-- Expected order of the Conway group $\mathrm{Co}_2$. -/
@[simp, grind =] theorem expectedOrder_Co2 :
    Co2.expectedOrder = 2 ^ 18 * 3 ^ 6 * 5 ^ 3 * 7 * 11 * 23 := rfl

/-- Expected order of the Conway group $\mathrm{Co}_3$. -/
@[simp, grind =] theorem expectedOrder_Co3 :
    Co3.expectedOrder = 2 ^ 10 * 3 ^ 7 * 5 ^ 3 * 7 * 11 * 23 := rfl

/-- Expected order of the Fischer group $\mathrm{Fi}_{22}$. -/
@[simp, grind =] theorem expectedOrder_Fi22 :
    Fi22.expectedOrder = 2 ^ 17 * 3 ^ 9 * 5 ^ 2 * 7 * 11 * 13 := rfl

/-- Expected order of the Fischer group $\mathrm{Fi}_{23}$. -/
@[simp, grind =] theorem expectedOrder_Fi23 :
    Fi23.expectedOrder = 2 ^ 18 * 3 ^ 13 * 5 ^ 2 * 7 * 11 * 13 * 17 * 23 := rfl

/-- Expected order of the Fischer group $\mathrm{Fi}_{24}'$. -/
@[simp, grind =] theorem expectedOrder_Fi24Prime :
    Fi24Prime.expectedOrder = 2 ^ 21 * 3 ^ 16 * 5 ^ 2 * 7 ^ 3 * 11 * 13 * 17 * 23 * 29 := rfl

/-- Expected order of the Harada–Norton group $\mathrm{HN}$. -/
@[simp, grind =] theorem expectedOrder_HN :
    HN.expectedOrder = 2 ^ 14 * 3 ^ 6 * 5 ^ 6 * 7 * 11 * 19 := rfl

/-- Expected order of the Lyons group $\mathrm{Ly}$. -/
@[simp, grind =] theorem expectedOrder_Ly :
    Ly.expectedOrder = 2 ^ 8 * 3 ^ 7 * 5 ^ 6 * 7 * 11 * 31 * 37 * 67 := rfl

/-- Expected order of the Thompson group $\mathrm{Th}$. -/
@[simp, grind =] theorem expectedOrder_Th :
    Th.expectedOrder = 2 ^ 15 * 3 ^ 10 * 5 ^ 3 * 7 ^ 2 * 13 * 19 * 31 := rfl

/-- Expected order of the Baby Monster group $\mathbb{B}$. -/
@[simp, grind =] theorem expectedOrder_B :
    B.expectedOrder = 2 ^ 41 * 3 ^ 13 * 5 ^ 6 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 47 := rfl

/-- Expected order of the Monster group $\mathbb{M}$. -/
@[simp, grind =] theorem expectedOrder_M :
    M.expectedOrder = 2 ^ 46 * 3 ^ 20 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 * 19 * 23 * 29 *
      31 * 41 * 47 * 59 * 71 := rfl

private def ofOrderRank : Fin 26 → SporadicName
  | ⟨0, _⟩ => .M11 | ⟨1, _⟩ => .M12 | ⟨2, _⟩ => .J1 | ⟨3, _⟩ => .M22 | ⟨4, _⟩ => .J2
  | ⟨5, _⟩ => .M23 | ⟨6, _⟩ => .HS | ⟨7, _⟩ => .J3 | ⟨8, _⟩ => .M24 | ⟨9, _⟩ => .McL
  | ⟨10, _⟩ => .He | ⟨11, _⟩ => .Ru | ⟨12, _⟩ => .Suz | ⟨13, _⟩ => .ONan | ⟨14, _⟩ => .Co3
  | ⟨15, _⟩ => .Co2 | ⟨16, _⟩ => .Fi22 | ⟨17, _⟩ => .HN | ⟨18, _⟩ => .Ly | ⟨19, _⟩ => .Th
  | ⟨20, _⟩ => .Fi23 | ⟨21, _⟩ => .Co1 | ⟨22, _⟩ => .J4 | ⟨23, _⟩ => .Fi24Prime | ⟨24, _⟩ => .B
  | ⟨_ + 25, _⟩ => .M

private def orderRank : SporadicName → Fin 26
  | .M11 => 0 | .M12 => 1 | .J1 => 2 | .M22 => 3 | .J2 => 4 | .M23 => 5 | .HS => 6 | .J3 => 7
  | .M24 => 8 | .McL => 9 | .He => 10 | .Ru => 11 | .Suz => 12 | .ONan => 13 | .Co3 => 14
  | .Co2 => 15 | .Fi22 => 16 | .HN => 17 | .Ly => 18 | .Th => 19 | .Fi23 => 20 | .Co1 => 21
  | .J4 => 22 | .Fi24Prime => 23 | .B => 24 | .M => 25

private lemma ofOrderRank_orderRank (s : SporadicName) : ofOrderRank (orderRank s) = s := by
  cases s <;> rfl

private lemma strictMono_expectedOrder_ofOrderRank :
    StrictMono (fun i ↦ (ofOrderRank i).expectedOrder) :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [ofOrderRank]

/-- Every sporadic expected order is at least $N(M_{11}) = 7{,}920$. -/
theorem seven_thousand_nine_hundred_twenty_le_expectedOrder (s : SporadicName) :
    7920 ≤ s.expectedOrder := by
  have h := strictMono_expectedOrder_ofOrderRank.monotone (Fin.zero_le (orderRank s))
  rw [ofOrderRank_orderRank] at h; exact le_trans (by norm_num [ofOrderRank]) h

/-- Every sporadic expected order is divisible by $8$ (with minimal $2$-part $2^3$ on $J_1$). -/
theorem eight_dvd_expectedOrder (s : SporadicName) : 8 ∣ s.expectedOrder := by cases s <;> norm_num

/-- Every sporadic expected order is an even natural number. -/
theorem even_expectedOrder (s : SporadicName) : Even s.expectedOrder :=
  even_iff_two_dvd.mpr ((by decide : 2 ∣ 8).trans s.eight_dvd_expectedOrder)

/-- Every sporadic expected order is composite (not prime). -/
theorem not_prime_expectedOrder (s : SporadicName) : ¬ s.expectedOrder.Prime := fun hp ↦ by
  have h2 := hp.eq_one_or_self_of_dvd 2 (even_iff_two_dvd.mp s.even_expectedOrder)
  have hle := s.seven_thousand_nine_hundred_twenty_le_expectedOrder
  omega

/-- The twenty-six sporadic expected orders are pairwise distinct. -/
theorem expectedOrder_injective : Function.Injective SporadicName.expectedOrder := fun s₁ s₂ h ↦ by
  rw [← ofOrderRank_orderRank s₁, ← ofOrderRank_orderRank s₂] at h
  exact (ofOrderRank_orderRank s₁).symm.trans <|
    (congrArg ofOrderRank (strictMono_expectedOrder_ofOrderRank.injective h)).trans
      (ofOrderRank_orderRank s₂)

/-- Two sporadic names have equal expected order if and only if they are equal. -/
@[simp] theorem expectedOrder_eq_iff {s₁ s₂ : SporadicName} :
    s₁.expectedOrder = s₂.expectedOrder ↔ s₁ = s₂ := expectedOrder_injective.eq_iff

/-- Two multiplicative structures whose cardinalities equal distinct sporadic expected orders admit
no multiplicative equivalence. -/
theorem isEmpty_mulEquiv_of_natCard_eq_expectedOrder {H₁ H₂ : Type*} [Mul H₁] [Mul H₂]
    {s₁ s₂ : SporadicName} (h₁ : Nat.card H₁ = s₁.expectedOrder)
    (h₂ : Nat.card H₂ = s₂.expectedOrder) (hne : s₁ ≠ s₂) : IsEmpty (H₁ ≃* H₂) :=
  ⟨fun e ↦ hne <| expectedOrder_injective <| by rw [← h₁, ← h₂, Nat.card_congr e.toEquiv]⟩

/-- No multiplicative structure whose cardinality equals a sporadic expected order is
multiplicatively equivalent to a prime-order cyclic group `Multiplicative (ZMod p)`. -/
theorem isEmpty_mulEquiv_cyclic_of_natCard_eq_expectedOrder {H : Type*} [Mul H]
    {s : SporadicName} {p : ℕ} (hH : Nat.card H = s.expectedOrder) (hp : p.Prime) :
    IsEmpty (H ≃* Multiplicative (ZMod p)) :=
  ⟨fun e ↦ s.not_prime_expectedOrder <| by
    rwa [← hH, Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]⟩

end SporadicName

namespace LieTypeIndex

/-- Center-order divisor $z(d)$ of the simply connected Chevalley group attached to a Lie-type
index $d$. -/
def centerOrder : LieTypeIndex → ℕ
  | .A r q => Nat.gcd (r + 1) (q.card - 1) | .twistedA r q => Nat.gcd (r + 1) (q.card + 1)
  | .B _ q | .C _ q | .E7 q => Nat.gcd 2 (q.card - 1)
  | .D r q => Nat.gcd 4 (q.card ^ r - 1) | .twistedD r q => Nat.gcd 4 (q.card ^ r + 1)
  | .E6 q => Nat.gcd 3 (q.card - 1) | .twistedE6 q => Nat.gcd 3 (q.card + 1)
  | .E8 _ | .F4 _ | .G2 _ | .trialityD4 _ | .suzuki _ | .reeG2 _ | .reeF4 _ | .tits => 1

/-- Definitional equality unfolding `TauCeti.LieTypeIndex.centerOrder`. -/
theorem centerOrder_def (d : LieTypeIndex) :
    d.centerOrder =
      match d with
      | .A r q => Nat.gcd (r + 1) (q.card - 1) | .twistedA r q => Nat.gcd (r + 1) (q.card + 1)
      | .B _ q | .C _ q | .E7 q => Nat.gcd 2 (q.card - 1)
      | .D r q => Nat.gcd 4 (q.card ^ r - 1) | .twistedD r q => Nat.gcd 4 (q.card ^ r + 1)
      | .E6 q => Nat.gcd 3 (q.card - 1) | .twistedE6 q => Nat.gcd 3 (q.card + 1)
      | .E8 _ | .F4 _ | .G2 _ | .trialityD4 _ | .suzuki _ | .reeG2 _ | .reeF4 _ | .tits => 1 := rfl

/-- Center-order divisor for untwisted type $A_r(q)$. -/
@[simp, grind =] theorem centerOrder_A (r : ℕ) (q : PrimePower) :
    (A r q).centerOrder = Nat.gcd (r + 1) (q.card - 1) := rfl

/-- Center-order divisor for twisted type ${}^2 A_r(q)$. -/
@[simp, grind =] theorem centerOrder_twistedA (r : ℕ) (q : PrimePower) :
    (twistedA r q).centerOrder = Nat.gcd (r + 1) (q.card + 1) := rfl

/-- Center-order divisor for untwisted type $B_r(q)$. -/
@[simp, grind =] theorem centerOrder_B (r : ℕ) (q : PrimePower) :
    (B r q).centerOrder = Nat.gcd 2 (q.card - 1) := rfl

/-- Center-order divisor for untwisted type $C_r(q)$. -/
@[simp, grind =] theorem centerOrder_C (r : ℕ) (q : PrimePower) :
    (C r q).centerOrder = Nat.gcd 2 (q.card - 1) := rfl

/-- Center-order divisor for untwisted type $D_r(q)$. -/
@[simp, grind =] theorem centerOrder_D (r : ℕ) (q : PrimePower) :
    (D r q).centerOrder = Nat.gcd 4 (q.card ^ r - 1) := rfl

/-- Center-order divisor for twisted type ${}^2 D_r(q)$. -/
@[simp, grind =] theorem centerOrder_twistedD (r : ℕ) (q : PrimePower) :
    (twistedD r q).centerOrder = Nat.gcd 4 (q.card ^ r + 1) := rfl

/-- Center-order divisor for untwisted type $E_6(q)$. -/
@[simp, grind =] theorem centerOrder_E6 (q : PrimePower) :
    (E6 q).centerOrder = Nat.gcd 3 (q.card - 1) := rfl

/-- Center-order divisor for twisted type ${}^2 E_6(q)$. -/
@[simp, grind =] theorem centerOrder_twistedE6 (q : PrimePower) :
    (twistedE6 q).centerOrder = Nat.gcd 3 (q.card + 1) := rfl

/-- Center-order divisor for untwisted type $E_7(q)$. -/
@[simp, grind =] theorem centerOrder_E7 (q : PrimePower) :
    (E7 q).centerOrder = Nat.gcd 2 (q.card - 1) := rfl

/-- Center-order divisor for untwisted type $E_8(q)$. -/
@[simp, grind =] theorem centerOrder_E8 (q : PrimePower) : (E8 q).centerOrder = 1 := rfl

/-- Center-order divisor for untwisted type $F_4(q)$. -/
@[simp, grind =] theorem centerOrder_F4 (q : PrimePower) : (F4 q).centerOrder = 1 := rfl

/-- Center-order divisor for untwisted type $G_2(q)$. -/
@[simp, grind =] theorem centerOrder_G2 (q : PrimePower) : (G2 q).centerOrder = 1 := rfl

/-- Center-order divisor for triality type ${}^3 D_4(q)$. -/
@[simp, grind =] theorem centerOrder_trialityD4 (q : PrimePower) :
    (trialityD4 q).centerOrder = 1 := rfl

/-- Center-order divisor for the Suzuki family ${}^2 B_2(2^{2m+1})$. -/
@[simp, grind =] theorem centerOrder_suzuki (m : ℕ) : (suzuki m).centerOrder = 1 := rfl

/-- Center-order divisor for the small Ree family ${}^2 G_2(3^{2m+1})$. -/
@[simp, grind =] theorem centerOrder_reeG2 (m : ℕ) : (reeG2 m).centerOrder = 1 := rfl

/-- Center-order divisor for the large Ree family ${}^2 F_4(2^{2m+1})$. -/
@[simp, grind =] theorem centerOrder_reeF4 (m : ℕ) : (reeF4 m).centerOrder = 1 := rfl

/-- Center-order divisor for the Tits group ${}^2 F_4(2)'$. -/
@[simp, grind =] theorem centerOrder_tits : tits.centerOrder = 1 := rfl

/-- The center-order divisor $z(d)$ of every Lie-type index is strictly positive. -/
theorem centerOrder_pos (d : LieTypeIndex) : 0 < d.centerOrder := by
  cases d <;> simp only [centerOrder] <;>
    first | exact Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _) | decide

/-- Universal Chevalley order polynomial $U(d)$ across all seventeen Lie-type families (including
the Tits group order $2^{11} \cdot 3^3 \cdot 5^2 \cdot 13 = 17{,}971{,}200$). -/
def chevalleyOrder : LieTypeIndex → ℕ
  | .A r q => q.card ^ (r * (r + 1) / 2) * ∏ i ∈ Finset.Icc 2 (r + 1), (q.card ^ i - 1)
  | .twistedA r q =>
      q.card ^ (r * (r + 1) / 2) *
        ∏ i ∈ Finset.Icc 2 (r + 1), (if Even i then q.card ^ i - 1 else q.card ^ i + 1)
  | .B r q | .C r q => q.card ^ (r ^ 2) * ∏ i ∈ Finset.Icc 1 r, (q.card ^ (2 * i) - 1)
  | .D r q =>
      q.card ^ (r * (r - 1)) * (q.card ^ r - 1) * ∏ i ∈ Finset.Icc 1 (r - 1), (q.card ^ (2 * i) - 1)
  | .twistedD r q =>
      q.card ^ (r * (r - 1)) * (q.card ^ r + 1) * ∏ i ∈ Finset.Icc 1 (r - 1), (q.card ^ (2 * i) - 1)
  | .E6 q =>
      q.card ^ 36 * ((q.card ^ 2 - 1) * (q.card ^ 5 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) *
        (q.card ^ 9 - 1) * (q.card ^ 12 - 1))
  | .twistedE6 q =>
      q.card ^ 36 * ((q.card ^ 2 - 1) * (q.card ^ 5 + 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) *
        (q.card ^ 9 + 1) * (q.card ^ 12 - 1))
  | .E7 q =>
      q.card ^ 63 * ((q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) * (q.card ^ 10 - 1) *
        (q.card ^ 12 - 1) * (q.card ^ 14 - 1) * (q.card ^ 18 - 1))
  | .E8 q =>
      q.card ^ 120 * ((q.card ^ 2 - 1) * (q.card ^ 8 - 1) * (q.card ^ 12 - 1) * (q.card ^ 14 - 1) *
        (q.card ^ 18 - 1) * (q.card ^ 20 - 1) * (q.card ^ 24 - 1) * (q.card ^ 30 - 1))
  | .F4 q =>
      q.card ^ 24 * (q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) * (q.card ^ 12 - 1)
  | .G2 q => q.card ^ 6 * (q.card ^ 2 - 1) * (q.card ^ 6 - 1)
  | .trialityD4 q =>
      q.card ^ 12 * (q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 + q.card ^ 4 + 1)
  | .suzuki m => let q2 := 2 ^ (2 * m + 1); q2 ^ 2 * (q2 ^ 2 + 1) * (q2 - 1)
  | .reeG2 m => let q3 := 3 ^ (2 * m + 1); q3 ^ 3 * (q3 ^ 3 + 1) * (q3 - 1)
  | .reeF4 m => let q := 2 ^ (2 * m + 1); q ^ 12 * (q ^ 6 + 1) * (q ^ 4 - 1) * (q ^ 3 + 1) * (q - 1)
  | .tits => 2 ^ 11 * 3 ^ 3 * 5 ^ 2 * 13

/-- Definitional equality unfolding `TauCeti.LieTypeIndex.chevalleyOrder`. -/
theorem chevalleyOrder_def (d : LieTypeIndex) :
    d.chevalleyOrder =
      match d with
      | .A r q => q.card ^ (r * (r + 1) / 2) * ∏ i ∈ Finset.Icc 2 (r + 1), (q.card ^ i - 1)
      | .twistedA r q =>
          q.card ^ (r * (r + 1) / 2) *
            ∏ i ∈ Finset.Icc 2 (r + 1), (if Even i then q.card ^ i - 1 else q.card ^ i + 1)
      | .B r q | .C r q => q.card ^ (r ^ 2) * ∏ i ∈ Finset.Icc 1 r, (q.card ^ (2 * i) - 1)
      | .D r q =>
          q.card ^ (r * (r - 1)) * (q.card ^ r - 1) *
            ∏ i ∈ Finset.Icc 1 (r - 1), (q.card ^ (2 * i) - 1)
      | .twistedD r q =>
          q.card ^ (r * (r - 1)) * (q.card ^ r + 1) *
            ∏ i ∈ Finset.Icc 1 (r - 1), (q.card ^ (2 * i) - 1)
      | .E6 q =>
          q.card ^ 36 * ((q.card ^ 2 - 1) * (q.card ^ 5 - 1) * (q.card ^ 6 - 1) *
            (q.card ^ 8 - 1) * (q.card ^ 9 - 1) * (q.card ^ 12 - 1))
      | .twistedE6 q =>
          q.card ^ 36 * ((q.card ^ 2 - 1) * (q.card ^ 5 + 1) * (q.card ^ 6 - 1) *
            (q.card ^ 8 - 1) * (q.card ^ 9 + 1) * (q.card ^ 12 - 1))
      | .E7 q =>
          q.card ^ 63 * ((q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) *
            (q.card ^ 10 - 1) * (q.card ^ 12 - 1) * (q.card ^ 14 - 1) * (q.card ^ 18 - 1))
      | .E8 q =>
          q.card ^ 120 * ((q.card ^ 2 - 1) * (q.card ^ 8 - 1) * (q.card ^ 12 - 1) *
            (q.card ^ 14 - 1) * (q.card ^ 18 - 1) * (q.card ^ 20 - 1) * (q.card ^ 24 - 1) *
            (q.card ^ 30 - 1))
      | .F4 q =>
          q.card ^ 24 * (q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) * (q.card ^ 12 - 1)
      | .G2 q => q.card ^ 6 * (q.card ^ 2 - 1) * (q.card ^ 6 - 1)
      | .trialityD4 q =>
          q.card ^ 12 * (q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 + q.card ^ 4 + 1)
      | .suzuki m => let q2 := 2 ^ (2 * m + 1); q2 ^ 2 * (q2 ^ 2 + 1) * (q2 - 1)
      | .reeG2 m => let q3 := 3 ^ (2 * m + 1); q3 ^ 3 * (q3 ^ 3 + 1) * (q3 - 1)
      | .reeF4 m =>
          let q := 2 ^ (2 * m + 1); q ^ 12 * (q ^ 6 + 1) * (q ^ 4 - 1) * (q ^ 3 + 1) * (q - 1)
      | .tits => 2 ^ 11 * 3 ^ 3 * 5 ^ 2 * 13 := rfl

/-- Universal Chevalley order for untwisted type $A_r(q)$. -/
@[simp, grind =] theorem chevalleyOrder_A (r : ℕ) (q : PrimePower) :
    (A r q).chevalleyOrder =
      q.card ^ (r * (r + 1) / 2) * ∏ i ∈ Finset.Icc 2 (r + 1), (q.card ^ i - 1) := rfl

/-- Universal Chevalley order for twisted type ${}^2 A_r(q)$. -/
@[simp, grind =] theorem chevalleyOrder_twistedA (r : ℕ) (q : PrimePower) :
    (twistedA r q).chevalleyOrder =
      q.card ^ (r * (r + 1) / 2) *
        ∏ i ∈ Finset.Icc 2 (r + 1), (if Even i then q.card ^ i - 1 else q.card ^ i + 1) := rfl

/-- Universal Chevalley order for untwisted type $B_r(q)$. -/
@[simp, grind =] theorem chevalleyOrder_B (r : ℕ) (q : PrimePower) :
    (B r q).chevalleyOrder = q.card ^ (r ^ 2) * ∏ i ∈ Finset.Icc 1 r, (q.card ^ (2 * i) - 1) := rfl

/-- Universal Chevalley order for untwisted type $C_r(q)$. -/
@[simp, grind =] theorem chevalleyOrder_C (r : ℕ) (q : PrimePower) :
    (C r q).chevalleyOrder = q.card ^ (r ^ 2) * ∏ i ∈ Finset.Icc 1 r, (q.card ^ (2 * i) - 1) := rfl

/-- Universal Chevalley order for untwisted type $D_r(q)$. -/
@[simp, grind =] theorem chevalleyOrder_D (r : ℕ) (q : PrimePower) :
    (D r q).chevalleyOrder =
      q.card ^ (r * (r - 1)) * (q.card ^ r - 1) *
        ∏ i ∈ Finset.Icc 1 (r - 1), (q.card ^ (2 * i) - 1) := rfl

/-- Universal Chevalley order for twisted type ${}^2 D_r(q)$. -/
@[simp, grind =] theorem chevalleyOrder_twistedD (r : ℕ) (q : PrimePower) :
    (twistedD r q).chevalleyOrder =
      q.card ^ (r * (r - 1)) * (q.card ^ r + 1) *
        ∏ i ∈ Finset.Icc 1 (r - 1), (q.card ^ (2 * i) - 1) := rfl

/-- Universal Chevalley order for untwisted type $E_6(q)$. -/
@[simp, grind =] theorem chevalleyOrder_E6 (q : PrimePower) :
    (E6 q).chevalleyOrder =
      q.card ^ 36 * ((q.card ^ 2 - 1) * (q.card ^ 5 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) *
        (q.card ^ 9 - 1) * (q.card ^ 12 - 1)) := rfl

/-- Universal Chevalley order for twisted type ${}^2 E_6(q)$. -/
@[simp, grind =] theorem chevalleyOrder_twistedE6 (q : PrimePower) :
    (twistedE6 q).chevalleyOrder =
      q.card ^ 36 * ((q.card ^ 2 - 1) * (q.card ^ 5 + 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) *
        (q.card ^ 9 + 1) * (q.card ^ 12 - 1)) := rfl

/-- Universal Chevalley order for untwisted type $E_7(q)$. -/
@[simp, grind =] theorem chevalleyOrder_E7 (q : PrimePower) :
    (E7 q).chevalleyOrder =
      q.card ^ 63 * ((q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) * (q.card ^ 10 - 1) *
        (q.card ^ 12 - 1) * (q.card ^ 14 - 1) * (q.card ^ 18 - 1)) := rfl

/-- Universal Chevalley order for untwisted type $E_8(q)$. -/
@[simp, grind =] theorem chevalleyOrder_E8 (q : PrimePower) :
    (E8 q).chevalleyOrder =
      q.card ^ 120 * ((q.card ^ 2 - 1) * (q.card ^ 8 - 1) * (q.card ^ 12 - 1) * (q.card ^ 14 - 1) *
        (q.card ^ 18 - 1) * (q.card ^ 20 - 1) * (q.card ^ 24 - 1) * (q.card ^ 30 - 1)) := rfl

/-- Universal Chevalley order for untwisted type $F_4(q)$. -/
@[simp, grind =] theorem chevalleyOrder_F4 (q : PrimePower) :
    (F4 q).chevalleyOrder =
      q.card ^ 24 * (q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) *
        (q.card ^ 12 - 1) := rfl

/-- Universal Chevalley order for untwisted type $G_2(q)$. -/
@[simp, grind =] theorem chevalleyOrder_G2 (q : PrimePower) :
    (G2 q).chevalleyOrder = q.card ^ 6 * (q.card ^ 2 - 1) * (q.card ^ 6 - 1) := rfl

/-- Universal Chevalley order for triality type ${}^3 D_4(q)$. -/
@[simp, grind =] theorem chevalleyOrder_trialityD4 (q : PrimePower) :
    (trialityD4 q).chevalleyOrder =
      q.card ^ 12 * (q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 + q.card ^ 4 + 1) := rfl

/-- Universal Chevalley order for the Suzuki family ${}^2 B_2(2^{2m+1})$. -/
@[simp, grind =] theorem chevalleyOrder_suzuki (m : ℕ) :
    (suzuki m).chevalleyOrder =
      (2 ^ (2 * m + 1)) ^ 2 * ((2 ^ (2 * m + 1)) ^ 2 + 1) * (2 ^ (2 * m + 1) - 1) := rfl

/-- Universal Chevalley order for the small Ree family ${}^2 G_2(3^{2m+1})$. -/
@[simp, grind =] theorem chevalleyOrder_reeG2 (m : ℕ) :
    (reeG2 m).chevalleyOrder =
      (3 ^ (2 * m + 1)) ^ 3 * ((3 ^ (2 * m + 1)) ^ 3 + 1) * (3 ^ (2 * m + 1) - 1) := rfl

/-- Universal Chevalley order for the large Ree family ${}^2 F_4(2^{2m+1})$. -/
@[simp, grind =] theorem chevalleyOrder_reeF4 (m : ℕ) :
    (reeF4 m).chevalleyOrder =
      (2 ^ (2 * m + 1)) ^ 12 * ((2 ^ (2 * m + 1)) ^ 6 + 1) * ((2 ^ (2 * m + 1)) ^ 4 - 1) *
        ((2 ^ (2 * m + 1)) ^ 3 + 1) * (2 ^ (2 * m + 1) - 1) := rfl

/-- Universal Chevalley order for the Tits group ${}^2 F_4(2)'$. -/
@[simp, grind =] theorem chevalleyOrder_tits :
    tits.chevalleyOrder = 2 ^ 11 * 3 ^ 3 * 5 ^ 2 * 13 := rfl

private lemma intCast_chevalleyFactor (q : PrimePower) (i : ℕ) :
    ((if Even i then q.card ^ i - 1 else q.card ^ i + 1 : ℕ) : ℤ) =
      (q.card : ℤ) ^ i - (-1 : ℤ) ^ i := by
  have h1 : 1 ≤ q.card ^ i := Nat.one_le_pow i q.card (by have := q.isPrimePow_card.two_le; omega)
  by_cases hi : Even i
  · simp only [hi, ↓reduceIte, hi.neg_one_pow, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
  · have hodd : Odd i := Nat.not_even_iff_odd.mp hi
    simp only [hi, ↓reduceIte, hodd.neg_one_pow, sub_neg_eq_add, Nat.cast_add, Nat.cast_pow,
      Nat.cast_one]

/-- Exact $\mathbb{Z}$-cast identity for `chevalleyOrder` on ${}^2 A_r(q)$, matching the signed
degree-product polynomial $q^{r(r+1)/2} \prod_{i=2}^{r+1} (q^i - (-1)^i)$ without natural-number
subtraction clamping. -/
theorem intCast_chevalleyOrder_twistedA (r : ℕ) (q : PrimePower) :
    ((twistedA r q).chevalleyOrder : ℤ) =
      (q.card : ℤ) ^ (r * (r + 1) / 2) *
        ∏ i ∈ Finset.Icc 2 (r + 1), ((q.card : ℤ) ^ i - (-1 : ℤ) ^ i) := by
  simp only [chevalleyOrder_twistedA, Nat.cast_mul, Nat.cast_pow, Finset.prod_natCast,
    intCast_chevalleyFactor]

private lemma intCast_sub_one_pow (q : PrimePower) (d : ℕ) :
    ((q.card ^ d - 1 : ℕ) : ℤ) = (q.card : ℤ) ^ d - 1 := by
  rw [Nat.cast_sub (Nat.one_le_pow d q.card (by have := q.isPrimePow_card.two_le; omega)),
    Nat.cast_pow, Nat.cast_one]

/-- Exact $\mathbb{Z}$-cast identity for `chevalleyOrder` on ${}^2 E_6(q)$, matching
$q^{36} \prod_{d \in \{2,5,6,8,9,12\}} (q^d - (-1)^d)$ without subtraction clamping. -/
theorem intCast_chevalleyOrder_twistedE6 (q : PrimePower) :
    ((twistedE6 q).chevalleyOrder : ℤ) =
      (q.card : ℤ) ^ 36 *
        ∏ d ∈ ({2, 5, 6, 8, 9, 12} : Finset ℕ), ((q.card : ℤ) ^ d - (-1 : ℤ) ^ d) := by
  have hp : ∏ d ∈ ({2, 5, 6, 8, 9, 12} : Finset ℕ), ((q.card : ℤ) ^ d - (-1 : ℤ) ^ d) =
      ((q.card : ℤ) ^ 2 - 1) * ((q.card : ℤ) ^ 5 + 1) * ((q.card : ℤ) ^ 6 - 1) *
        ((q.card : ℤ) ^ 8 - 1) * ((q.card : ℤ) ^ 9 + 1) * ((q.card : ℤ) ^ 12 - 1) := by
    repeat rw [Finset.prod_insert (by decide)]
    rw [Finset.prod_singleton]; norm_num; ring
  simp only [chevalleyOrder_twistedE6, hp, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
    intCast_sub_one_pow]

end LieTypeIndex

namespace ValidLieTypeIndex

/-- Center-order divisor $z(d)$ of a valid Lie-type index $d$. -/
def centerOrder (d : ValidLieTypeIndex) : ℕ := d.val.centerOrder

/-- Definitional equality unfolding `TauCeti.ValidLieTypeIndex.centerOrder`. -/
theorem centerOrder_def (d : ValidLieTypeIndex) : d.centerOrder = d.val.centerOrder := rfl

/-- Evaluation of `centerOrder` on a subtype witness `⟨d, hd⟩`. -/
@[simp, grind =] theorem centerOrder_mk (d : LieTypeIndex) (hd : d.Valid) :
    ValidLieTypeIndex.centerOrder ⟨d, hd⟩ = d.centerOrder := rfl

/-- Universal Chevalley order polynomial $U(d)$ of a valid Lie-type index $d$. -/
def chevalleyOrder (d : ValidLieTypeIndex) : ℕ := d.val.chevalleyOrder

/-- Definitional equality unfolding `TauCeti.ValidLieTypeIndex.chevalleyOrder`. -/
theorem chevalleyOrder_def (d : ValidLieTypeIndex) : d.chevalleyOrder = d.val.chevalleyOrder := rfl

/-- Evaluation of `chevalleyOrder` on a subtype witness `⟨d, hd⟩`. -/
@[simp, grind =] theorem chevalleyOrder_mk (d : LieTypeIndex) (hd : d.Valid) :
    ValidLieTypeIndex.chevalleyOrder ⟨d, hd⟩ = d.chevalleyOrder := rfl

/-- Expected simple-group order $N(d) = U(d) / z(d)$ of a valid Lie-type index $d$. -/
def expectedOrder (d : ValidLieTypeIndex) : ℕ := d.chevalleyOrder / d.centerOrder

/-- Definitional equality unfolding `TauCeti.ValidLieTypeIndex.expectedOrder`. -/
theorem expectedOrder_def (d : ValidLieTypeIndex) :
    d.expectedOrder = d.chevalleyOrder / d.centerOrder := rfl

/-- Evaluation of `expectedOrder` on a subtype witness `⟨d, hd⟩`. -/
@[simp, grind =] theorem expectedOrder_mk (d : LieTypeIndex) (hd : d.Valid) :
    ValidLieTypeIndex.expectedOrder ⟨d, hd⟩ = d.chevalleyOrder / d.centerOrder := rfl

/-- The center-order divisor $z(d)$ of every valid Lie-type index is strictly positive. -/
theorem centerOrder_pos (d : ValidLieTypeIndex) : 0 < d.centerOrder := d.val.centerOrder_pos

private lemma sq_sub_one_eq (q : ℕ) : q ^ 2 - 1 = (q + 1) * (q - 1) := by
  simpa using Nat.sq_sub_sq q 1

private lemma sub_one_dvd_sq_sub_one (q : ℕ) : q - 1 ∣ q ^ 2 - 1 :=
  ⟨q + 1, by rw [sq_sub_one_eq, mul_comm]⟩

private lemma add_one_dvd_sq_sub_one (q : ℕ) : q + 1 ∣ q ^ 2 - 1 :=
  ⟨q - 1, sq_sub_one_eq q⟩

/-- On every valid Lie-type index $d$, the center-order greatest common divisor $z(d)$ divides the
universal Chevalley order polynomial $U(d)$ without remainder. -/
theorem centerOrder_dvd_chevalleyOrder (d : ValidLieTypeIndex) :
    d.centerOrder ∣ d.chevalleyOrder := by
  obtain ⟨d, hvalid⟩ := d
  have hrange := ((LieTypeIndex.valid_iff d).mp hvalid).1
  rw [LieTypeIndex.inStandardRange_iff] at hrange
  change d.centerOrder ∣ d.chevalleyOrder
  cases d with
  | A r q =>
    exact (Nat.gcd_dvd_right _ _).trans ((sub_one_dvd_sq_sub_one q.card).trans
      ((Finset.dvd_prod_of_mem (fun i ↦ q.card ^ i - 1)
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).trans (dvd_mul_left _ _)))
  | twistedA r q =>
    refine (Nat.gcd_dvd_right _ _).trans ((add_one_dvd_sq_sub_one q.card).trans ?_)
    have hdvd := Finset.dvd_prod_of_mem
      (fun i ↦ if Even i then q.card ^ i - 1 else q.card ^ i + 1)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩ : 2 ∈ Finset.Icc 2 (r + 1))
    simpa [LieTypeIndex.chevalleyOrder] using hdvd.trans (dvd_mul_left _ _)
  | B r q | C r q =>
    refine (Nat.gcd_dvd_right _ _).trans ((sub_one_dvd_sq_sub_one q.card).trans ?_)
    have hdvd := Finset.dvd_prod_of_mem (fun i ↦ q.card ^ (2 * i) - 1)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩ : 1 ∈ Finset.Icc 1 r)
    simpa [LieTypeIndex.chevalleyOrder] using hdvd.trans (dvd_mul_left _ _)
  | D r q | twistedD r q =>
    exact (Nat.gcd_dvd_right _ _).trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
  | E6 q | E7 q =>
    refine (Nat.gcd_dvd_right _ _).trans ((sub_one_dvd_sq_sub_one q.card).trans ?_)
    simp only [LieTypeIndex.chevalleyOrder]
    exact dvd_mul_of_dvd_right
      (by repeat' first | exact dvd_mul_right _ _ | apply dvd_mul_of_dvd_left) _
  | twistedE6 q =>
    refine (Nat.gcd_dvd_right _ _).trans ((add_one_dvd_sq_sub_one q.card).trans ?_)
    simp only [LieTypeIndex.chevalleyOrder]
    exact dvd_mul_of_dvd_right
      (by repeat' first | exact dvd_mul_right _ _ | apply dvd_mul_of_dvd_left) _
  | E8 _ | F4 _ | G2 _ | trialityD4 _ | suzuki _ | reeG2 _ | reeF4 _ | tits => exact one_dvd _

/-- Exact product recovery $z(d) \cdot N(d) = U(d)$ on every valid Lie-type index $d$. -/
theorem centerOrder_mul_expectedOrder (d : ValidLieTypeIndex) :
    d.centerOrder * d.expectedOrder = d.chevalleyOrder :=
  Nat.mul_div_cancel' d.centerOrder_dvd_chevalleyOrder

/-- On every valid Lie-type index $d$, $z(d)$ divides $U(d)$ in $\mathbb{Z}$ without remainder. -/
theorem intCast_centerOrder_dvd_chevalleyOrder (d : ValidLieTypeIndex) :
    (d.centerOrder : ℤ) ∣ (d.chevalleyOrder : ℤ) :=
  Int.ofNat_dvd.mpr d.centerOrder_dvd_chevalleyOrder

/-- Exact integer product recovery $N(d) \cdot z(d) = U(d)$ in $\mathbb{Z}$ on every valid Lie-type
index $d$. -/
theorem intCast_expectedOrder_mul_centerOrder (d : ValidLieTypeIndex) :
    (d.expectedOrder : ℤ) * (d.centerOrder : ℤ) = (d.chevalleyOrder : ℤ) := by
  exact_mod_cast Nat.div_mul_cancel d.centerOrder_dvd_chevalleyOrder

private lemma one_le_pow_sub_one {q i : ℕ} (hq : 2 ≤ q) (hi : 1 ≤ i) : 1 ≤ q ^ i - 1 := by
  have hpow : 2 ≤ q ^ i := le_trans hq (Nat.le_self_pow (by omega) q)
  omega

private lemma mul_le_prod_Icc {f : ℕ → ℕ} {a b : ℕ} (hab : a + 1 ≤ b)
    (hf : ∀ i ∈ Finset.Icc a b, 1 ≤ f i) : f a * f (a + 1) ≤ ∏ i ∈ Finset.Icc a b, f i := by
  have hsub : ({a, a + 1} : Finset ℕ) ⊆ Finset.Icc a b := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rw [Finset.mem_Icc]; omega
  have hp := Finset.prod_le_prod_of_subset_of_one_le hsub (fun i hi _ ↦ hf i hi)
  rwa [Finset.prod_pair (by omega)] at hp

private lemma one_le_prod_even_sub_one (q r : ℕ) (hq : 2 ≤ q) :
    1 ≤ ∏ i ∈ Finset.Icc 1 r, (q ^ (2 * i) - 1) :=
  Finset.one_le_prod fun i hi ↦ one_le_pow_sub_one hq (by rw [Finset.mem_Icc] at hi; omega)

private lemma pow_ge_of_ge {q n b m : ℕ} (hq : b ≤ q) (hn : m ≤ n) (hb : 1 ≤ b) :
    b ^ m ≤ q ^ n :=
  le_trans (Nat.pow_le_pow_left hq m) (Nat.pow_le_pow_right (le_trans hb hq) hn)

private lemma sixty_mul_le_A {r : ℕ} (q : PrimePower)
    (hrange : 1 ≤ r ∧ (r = 1 → 4 ≤ q.card)) :
    60 * (LieTypeIndex.A r q).centerOrder ≤ (LieTypeIndex.A r q).chevalleyOrder := by
  have hq := q.isPrimePow_card.two_le
  simp only [LieTypeIndex.centerOrder_A, LieTypeIndex.chevalleyOrder_A]
  rcases eq_or_lt_of_le hrange.1 with rfl | hr
  · rw [show Finset.Icc 2 2 = {2} by decide, Finset.prod_singleton]
    simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, pow_one]
    rcases eq_or_lt_of_le (hrange.2 rfl) with h4 | h5
    · rw [← h4]; decide
    · have h5' : 5 ≤ q.card := h5
      have hgcd := Nat.gcd_le_left (q.card - 1) (by decide : 0 < 2)
      have hsq : 24 ≤ q.card ^ 2 - 1 := by have := Nat.pow_le_pow_left h5' 2; omega
      exact le_trans (by omega : 60 * Nat.gcd 2 (q.card - 1) ≤ 5 * 24) (Nat.mul_le_mul h5' hsq)
  · have hgcd : Nat.gcd (r + 1) (q.card - 1) ≤ q.card - 1 := Nat.gcd_le_right _ (by omega)
    have hexp : 3 ≤ r * (r + 1) / 2 := show 6 / 2 ≤ r * (r + 1) / 2 from
      Nat.div_le_div_right (Nat.mul_le_mul hr (Nat.succ_le_succ hr))
    have hpr := mul_le_prod_Icc (f := fun i ↦ q.card ^ i - 1) (a := 2) (b := r + 1)
      (by omega) fun i hi ↦ one_le_pow_sub_one hq (by rw [Finset.mem_Icc] at hi; omega)
    simp only [Nat.reduceAdd] at hpr
    have h2 : 3 * (q.card - 1) ≤ q.card ^ 2 - 1 := by
      rw [sq_sub_one_eq]; exact Nat.mul_le_mul_right _ (by omega)
    have h3 : 7 ≤ q.card ^ 3 - 1 := by have := Nat.pow_le_pow_left hq 3; omega
    exact le_trans (le_trans (Nat.mul_le_mul_left _ hgcd) (by omega : 60 * (q.card - 1) ≤
      8 * (3 * (q.card - 1) * 7))) (le_trans (Nat.mul_le_mul (pow_ge_of_ge hq hexp (by decide))
        (Nat.mul_le_mul h2 h3)) (Nat.mul_le_mul_left _ hpr))

private lemma sixty_mul_le_twistedA {r : ℕ} (q : PrimePower) (hr : 2 ≤ r) :
    60 * (LieTypeIndex.twistedA r q).centerOrder ≤ (LieTypeIndex.twistedA r q).chevalleyOrder := by
  have hq := q.isPrimePow_card.two_le
  simp only [LieTypeIndex.centerOrder_twistedA, LieTypeIndex.chevalleyOrder_twistedA]
  have hgcd : Nat.gcd (r + 1) (q.card + 1) ≤ q.card + 1 := Nat.gcd_le_right _ (by omega)
  have hexp : 3 ≤ r * (r + 1) / 2 := show 6 / 2 ≤ r * (r + 1) / 2 from
    Nat.div_le_div_right (Nat.mul_le_mul hr (Nat.succ_le_succ hr))
  have hpr := mul_le_prod_Icc
    (f := fun i ↦ if Even i then q.card ^ i - 1 else q.card ^ i + 1) (a := 2) (b := r + 1)
    (by omega) fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      by_cases he : Even i <;> simp only [he, ↓reduceIte]
      · exact one_le_pow_sub_one hq (by omega)
      · omega
  simp only [Nat.reduceAdd, show Even 2 by decide, show ¬ Even 3 by decide, ↓reduceIte] at hpr
  have h2 : q.card + 1 ≤ q.card ^ 2 - 1 := by
    rw [sq_sub_one_eq]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h3 : 9 ≤ q.card ^ 3 + 1 := by have := Nat.pow_le_pow_left hq 3; omega
  exact le_trans (le_trans (Nat.mul_le_mul_left _ hgcd) (by omega : 60 * (q.card + 1) ≤
    8 * ((q.card + 1) * 9))) (le_trans (Nat.mul_le_mul (pow_ge_of_ge hq hexp (by decide))
      (Nat.mul_le_mul h2 h3)) (Nat.mul_le_mul_left _ hpr))

private lemma le_mul_of_gcd_pow {g b e m : ℕ} (q : PrimePower) (hb : 0 < b)
    (hc : 60 * b ≤ 2 ^ e) (hm : 0 < m) : 60 * Nat.gcd b g ≤ q.card ^ e * m :=
  le_trans (le_trans (Nat.mul_le_mul_left 60 (Nat.gcd_le_left g hb)) hc)
    (le_trans (Nat.pow_le_pow_left q.isPrimePow_card.two_le e) (Nat.le_mul_of_pos_right _ hm))

/-- Every valid Lie-type index has expected order at least $60$. -/
theorem sixty_le_expectedOrder (d : ValidLieTypeIndex) : 60 ≤ d.expectedOrder := by
  suffices h : 60 * d.centerOrder ≤ d.chevalleyOrder by
    exact Nat.le_of_mul_le_mul_left (by rwa [mul_comm, d.centerOrder_mul_expectedOrder])
      d.centerOrder_pos
  obtain ⟨d, hvalid⟩ := d
  have hrange := ((LieTypeIndex.valid_iff d).mp hvalid).1
  rw [LieTypeIndex.inStandardRange_iff] at hrange
  change 60 * d.centerOrder ≤ d.chevalleyOrder
  cases d with
  | A r q => exact sixty_mul_le_A q hrange
  | twistedA r q => exact sixty_mul_le_twistedA q hrange.1
  | B r q =>
    have hq := q.isPrimePow_card.two_le
    have hgcd : 60 * (LieTypeIndex.B r q).centerOrder ≤ 16 * (3 * 15) := by
      have := Nat.gcd_le_left (q.card - 1) (by decide : 0 < 2)
      simp only [LieTypeIndex.centerOrder_B]; omega
    have hpr := mul_le_prod_Icc (f := fun i ↦ q.card ^ (2 * i) - 1) (a := 1) (b := r)
      (by omega) fun i hi ↦ one_le_pow_sub_one hq (by rw [Finset.mem_Icc] at hi; omega)
    simp only [Nat.reduceAdd, Nat.reduceMul] at hpr
    have h1 : 3 ≤ q.card ^ 2 - 1 := by have := Nat.pow_le_pow_left hq 2; omega
    have h2 : 15 ≤ q.card ^ 4 - 1 := by have := Nat.pow_le_pow_left hq 4; omega
    exact le_trans hgcd (le_trans (Nat.mul_le_mul
      (pow_ge_of_ge hq (Nat.pow_le_pow_left hrange.1 2) (by decide)) (Nat.mul_le_mul h1 h2))
      (Nat.mul_le_mul_left _ hpr))
  | C r q =>
    exact le_mul_of_gcd_pow q (by decide)
      (le_trans (by decide : 60 * 2 ≤ 2 ^ 9)
        (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hrange.1 2)))
      (one_le_prod_even_sub_one q.card r q.isPrimePow_card.two_le)
  | D r q | twistedD r q =>
    have hq := q.isPrimePow_card.two_le
    have hexp : 12 ≤ r * (r - 1) := Nat.mul_le_mul hrange (Nat.sub_le_sub_right hrange 1)
    simp only [LieTypeIndex.centerOrder, LieTypeIndex.chevalleyOrder, mul_assoc]
    refine le_mul_of_gcd_pow q (by decide)
      (le_trans (by decide : 60 * 4 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by decide) hexp))
      (Nat.mul_pos ?_ (one_le_prod_even_sub_one q.card (r - 1) hq))
    first | exact one_le_pow_sub_one hq (by omega) | exact Nat.succ_pos _
  | E6 q | twistedE6 q | E7 q =>
    simp only [LieTypeIndex.centerOrder, LieTypeIndex.chevalleyOrder]
    refine le_mul_of_gcd_pow q (by decide) (by norm_num) ?_
    repeat first
      | apply Nat.mul_pos
      | exact one_le_pow_sub_one q.isPrimePow_card.two_le (by decide)
      | exact Nat.succ_pos _
  | E8 q | F4 q | G2 q | trialityD4 q =>
    simp only [LieTypeIndex.centerOrder, LieTypeIndex.chevalleyOrder, mul_one, mul_assoc]
    refine le_trans (le_trans ?_ (Nat.pow_le_pow_left q.isPrimePow_card.two_le _))
      (Nat.le_mul_of_pos_right _ ?_)
    · norm_num
    · repeat first
        | apply Nat.mul_pos
        | exact one_le_pow_sub_one q.isPrimePow_card.two_le (by decide)
        | exact Nat.succ_pos _
  | suzuki m =>
    simp only [LieTypeIndex.centerOrder_suzuki, LieTypeIndex.chevalleyOrder_suzuki, mul_one,
      mul_assoc]
    have hq2 := pow_ge_of_ge (le_refl 2) (by omega : 3 ≤ 2 * m + 1) (by decide)
    exact le_trans (le_trans (by decide : 60 ≤ 8 ^ 2) (Nat.pow_le_pow_left hq2 2))
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega)))
  | reeG2 m =>
    simp only [LieTypeIndex.centerOrder_reeG2, LieTypeIndex.chevalleyOrder_reeG2, mul_one,
      mul_assoc]
    have hq3 := pow_ge_of_ge (le_refl 3) (by omega : 3 ≤ 2 * m + 1) (by decide)
    exact le_trans (le_trans (by decide : 60 ≤ 27 ^ 3) (Nat.pow_le_pow_left hq3 3))
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega)))
  | reeF4 m =>
    simp only [LieTypeIndex.centerOrder_reeF4, LieTypeIndex.chevalleyOrder_reeF4, mul_one,
      mul_assoc]
    have hq2 := pow_ge_of_ge (le_refl 2) (by omega : 3 ≤ 2 * m + 1) (by decide)
    have h4 := one_le_pow_sub_one (by omega : 2 ≤ 2 ^ (2 * m + 1)) (by decide : 1 ≤ 4)
    have h1 : 0 < 2 ^ (2 * m + 1) - 1 := by omega
    exact le_trans (le_trans (by norm_num : 60 ≤ 8 ^ 12) (Nat.pow_le_pow_left hq2 12))
      (Nat.le_mul_of_pos_right _ (by positivity))
  | tits => simp only [LieTypeIndex.centerOrder_tits, LieTypeIndex.chevalleyOrder_tits]; norm_num

private lemma two_dvd_div_of_two_pow_dvd {a b n : ℕ} (hdvd : b ∣ a) (ha : 2 ^ n ∣ a)
    (hb : ¬ 2 ^ n ∣ b) : 2 ∣ a / b := by
  by_contra h2
  have hcop := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).pow_left n
  exact hb (hcop.dvd_of_dvd_mul_right (by rwa [Nat.mul_div_cancel' hdvd]))

private lemma odd_of_not_two_dvd {q : ℕ} (hodd : ¬ 2 ∣ q) : Odd q :=
  Nat.not_even_iff_odd.mp fun he ↦ hodd (even_iff_two_dvd.mp he)

private lemma eight_dvd_sq_sub_one_of_odd {q : ℕ} (hodd : ¬ 2 ∣ q) : 8 ∣ q ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := odd_of_not_two_dvd hodd
  obtain ⟨m, hm⟩ : 2 ∣ k * (k + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self k)
  have hsq : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  exact ⟨m, by omega⟩

private lemma two_dvd_pow_sub_one_of_odd {q : ℕ} (i : ℕ) (hq : 1 ≤ q) (hodd : ¬ 2 ∣ q) :
    2 ∣ q ^ i - 1 := by
  obtain ⟨k, hk⟩ := (odd_of_not_two_dvd hodd).pow (n := i)
  have h1 : 1 ≤ q ^ i := Nat.one_le_pow i q hq
  exact ⟨k, by omega⟩

private lemma two_dvd_pow_add_one_of_odd {q : ℕ} (i : ℕ) (hodd : ¬ 2 ∣ q) : 2 ∣ q ^ i + 1 := by
  obtain ⟨k, hk⟩ := (odd_of_not_two_dvd hodd).pow (n := i)
  exact ⟨k + 1, by omega⟩

private lemma two_pow_add_one_dvd_prod_Icc {f : ℕ → ℕ} {r : ℕ} (hr : 1 ≤ r) (h2 : 4 ∣ f 2)
    (hi : ∀ i ∈ Finset.Icc 3 (r + 1), 2 ∣ f i) :
    2 ^ (r + 1) ∣ ∏ i ∈ Finset.Icc 2 (r + 1), f i := by
  have hsplit : Finset.Icc 2 (r + 1) = insert 2 (Finset.Icc 3 (r + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have htail : 2 ^ (r - 1) ∣ ∏ i ∈ Finset.Icc 3 (r + 1), f i := by
    have hcard : (Finset.Icc 3 (r + 1)).card = r - 1 := by rw [Nat.card_Icc]; omega
    rw [← hcard, ← Finset.prod_const]; exact Finset.prod_dvd_prod_of_dvd _ _ hi
  have hexp : 2 ^ (r + 1) = 4 * 2 ^ (r - 1) := by
    rw [show r + 1 = 2 + (r - 1) by omega, pow_add]; norm_num
  rw [hsplit, Finset.prod_insert (by simp), hexp]; exact mul_dvd_mul h2 htail

private lemma two_dvd_quot_of_even_odd {q e c m z : ℕ} (hdvd : z ∣ q ^ e * m) (he : 1 ≤ e)
    (hzd : z ∣ c) (hc_odd : 2 ∣ q → ¬ 2 ∣ c) (hn : ℕ)
    (hodd_m : ¬ 2 ∣ q → 2 ^ hn ∣ m ∧ ¬ 2 ^ hn ∣ z) : 2 ∣ (q ^ e * m) / z := by
  by_cases h2q : 2 ∣ q
  · have hqp : 2 ^ 1 ∣ q ^ e := by rw [pow_one]; exact dvd_pow h2q (by omega)
    exact two_dvd_div_of_two_pow_dvd hdvd (hqp.trans (dvd_mul_right _ _))
      (by rw [pow_one]; exact fun h2 ↦ hc_odd h2q (h2.trans hzd))
  · obtain ⟨hm, hz⟩ := hodd_m h2q
    exact two_dvd_div_of_two_pow_dvd hdvd (hm.trans (dvd_mul_left _ _)) hz

/-- Every valid Lie-type index has expected order divisible by $2$. -/
theorem two_dvd_expectedOrder (d : ValidLieTypeIndex) : 2 ∣ d.expectedOrder := by
  have hdvd := d.centerOrder_dvd_chevalleyOrder
  have hcpos := d.centerOrder_pos
  obtain ⟨d, hvalid⟩ := d
  simp only [centerOrder_mk, chevalleyOrder_mk, expectedOrder_mk] at hdvd hcpos ⊢
  have hrange := ((LieTypeIndex.valid_iff d).mp hvalid).1
  rw [LieTypeIndex.inStandardRange_iff] at hrange
  cases d with
  | A r q =>
    have hq := q.isPrimePow_card.two_le
    have hm : 1 ≤ r * (r + 1) / 2 := show 2 / 2 ≤ r * (r + 1) / 2 from
      Nat.div_le_div_right (Nat.mul_le_mul hrange.1 (Nat.succ_le_succ hrange.1))
    exact two_dvd_quot_of_even_odd hdvd hm (Nat.gcd_dvd_right _ _) (fun h2q ↦ by omega) (r + 1)
      fun h2q ↦ ⟨two_pow_add_one_dvd_prod_Icc hrange.1
          ((by decide : 4 ∣ 8).trans (eight_dvd_sq_sub_one_of_odd h2q))
          (fun i _ ↦ two_dvd_pow_sub_one_of_odd i (by omega) h2q),
        Nat.not_dvd_of_pos_of_lt hcpos
          (lt_of_le_of_lt (Nat.gcd_le_left _ (Nat.succ_pos r)) Nat.lt_two_pow_self)⟩
  | twistedA r q =>
    have hq := q.isPrimePow_card.two_le
    have hm : 1 ≤ r * (r + 1) / 2 := le_trans (by decide : 1 ≤ 3)
      (show 6 / 2 ≤ r * (r + 1) / 2 from
        Nat.div_le_div_right (Nat.mul_le_mul hrange.1 (Nat.succ_le_succ hrange.1)))
    refine two_dvd_quot_of_even_odd hdvd hm (Nat.gcd_dvd_right _ _) (fun h2q ↦ by omega) (r + 1)
      fun h2q ↦ ⟨two_pow_add_one_dvd_prod_Icc (by omega)
          (by simpa using (by decide : 4 ∣ 8).trans (eight_dvd_sq_sub_one_of_odd h2q)) fun i _ ↦ ?_,
        Nat.not_dvd_of_pos_of_lt hcpos
          (lt_of_le_of_lt (Nat.gcd_le_left _ (Nat.succ_pos r)) Nat.lt_two_pow_self)⟩
    by_cases he : Even i <;> simp only [he, ↓reduceIte]
    · exact two_dvd_pow_sub_one_of_odd i (by omega) h2q
    · exact two_dvd_pow_add_one_of_odd i h2q
  | B r q | C r q =>
    have hq := q.isPrimePow_card.two_le
    have hm : 1 ≤ r ^ 2 := by have := Nat.pow_le_pow_left (by omega : 2 ≤ r) 2; omega
    exact two_dvd_quot_of_even_odd hdvd hm (Nat.gcd_dvd_right _ _) (fun h2q ↦ by omega) 2 fun h2q ↦
      ⟨((by simpa using (by decide : 4 ∣ 8).trans (eight_dvd_sq_sub_one_of_odd h2q)) :
          2 ^ 2 ∣ q.card ^ (2 * 1) - 1).trans
          (Finset.dvd_prod_of_mem (fun i ↦ q.card ^ (2 * i) - 1)
            (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)),
        Nat.not_dvd_of_pos_of_lt hcpos (lt_of_le_of_lt (Nat.gcd_le_left _ (by decide)) (by decide))⟩
  | D r q | twistedD r q =>
    have hm : 1 ≤ r * (r - 1) :=
      le_trans (by decide : 1 ≤ 4 * 3) (Nat.mul_le_mul hrange (Nat.sub_le_sub_right hrange 1))
    simp only [LieTypeIndex.centerOrder, LieTypeIndex.chevalleyOrder, mul_assoc] at hdvd ⊢
    exact two_dvd_quot_of_even_odd hdvd hm (Nat.gcd_dvd_right _ _)
      (fun h2q ↦ by
        have hqr := dvd_pow h2q (by omega : r ≠ 0)
        first | omega | (have h1 := Nat.one_le_pow r q.card q.isPrimePow_card.pos; omega)) 3
      fun h2q ↦ ⟨(((by simpa using eight_dvd_sq_sub_one_of_odd h2q) :
            2 ^ 3 ∣ q.card ^ (2 * 1) - 1).trans
          (Finset.dvd_prod_of_mem (fun i ↦ q.card ^ (2 * i) - 1)
            (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))).trans (dvd_mul_left _ _),
        Nat.not_dvd_of_pos_of_lt hcpos (lt_of_le_of_lt (Nat.gcd_le_left _ (by decide)) (by decide))⟩
  | E6 q | twistedE6 q =>
    exact two_dvd_quot_of_even_odd hdvd (by decide) (Nat.gcd_dvd_left _ _) (fun _ ↦ by decide) 1
      fun h2q ↦ ⟨by
          have h2 : 2 ^ 1 ∣ q.card ^ 2 - 1 :=
            (by decide : 2 ^ 1 ∣ 8).trans (eight_dvd_sq_sub_one_of_odd h2q)
          repeat' first | exact h2.trans (dvd_mul_right _ _) | apply dvd_mul_of_dvd_left,
        by rw [pow_one]; exact fun h2 ↦ (by decide : ¬ 2 ∣ 3) (h2.trans (Nat.gcd_dvd_left _ _))⟩
  | E7 q =>
    have hq := q.isPrimePow_card.two_le
    exact two_dvd_quot_of_even_odd hdvd (by decide) (Nat.gcd_dvd_right _ _) (fun h2q ↦ by omega) 2
      fun h2q ↦ ⟨by
          have h4 : 2 ^ 2 ∣ q.card ^ 2 - 1 :=
            (by decide : 2 ^ 2 ∣ 8).trans (eight_dvd_sq_sub_one_of_odd h2q)
          repeat' first | exact h4.trans (dvd_mul_right _ _) | apply dvd_mul_of_dvd_left,
        Nat.not_dvd_of_pos_of_lt hcpos (lt_of_le_of_lt (Nat.gcd_le_left _ (by decide)) (by decide))⟩
  | E8 q | F4 q | G2 q | trialityD4 q =>
    simp only [LieTypeIndex.centerOrder, Nat.div_one, LieTypeIndex.chevalleyOrder, mul_assoc]
    by_cases h2q : 2 ∣ q.card
    · exact (dvd_pow h2q (by decide)).trans (dvd_mul_right _ _)
    · exact dvd_mul_of_dvd_right
        (((by decide : 2 ∣ 8).trans (eight_dvd_sq_sub_one_of_odd h2q)).trans (dvd_mul_right _ _)) _
  | suzuki m | reeF4 m =>
    simp only [LieTypeIndex.centerOrder, Nat.div_one, LieTypeIndex.chevalleyOrder, mul_assoc]
    exact (dvd_pow (dvd_pow_self 2 (by omega)) (by decide)).trans (dvd_mul_right _ _)
  | reeG2 m =>
    simp only [LieTypeIndex.centerOrder_reeG2, Nat.div_one, LieTypeIndex.chevalleyOrder_reeG2]
    have hodd : ¬ 2 ∣ 3 ^ (2 * m + 1) :=
      fun h2 ↦ absurd (Nat.prime_two.dvd_of_dvd_pow h2) (by decide)
    have h2 : 2 ∣ 3 ^ (2 * m + 1) - 1 := by
      simpa using two_dvd_pow_sub_one_of_odd 1 (Nat.one_le_pow _ 3 (by decide)) hodd
    exact h2.trans (dvd_mul_left _ _)
  | tits => simp only [LieTypeIndex.centerOrder_tits, LieTypeIndex.chevalleyOrder_tits]; decide

end ValidLieTypeIndex

namespace CFSGIndex

/-- Expected group order $N(i)$ on the preferred classification index set `TauCeti.CFSGIndex`. -/
def expectedOrder : CFSGIndex → ℕ
  | .cyclic p _ => p | .alternating n _ => n.factorial / 2
  | .lie d => d.expectedOrder | .sporadic s => s.expectedOrder

/-- Definitional equality unfolding `TauCeti.CFSGIndex.expectedOrder`. -/
theorem expectedOrder_def (i : CFSGIndex) :
    i.expectedOrder =
      match i with
      | .cyclic p _ => p | .alternating n _ => n.factorial / 2
      | .lie d => d.expectedOrder | .sporadic s => s.expectedOrder := rfl

/-- Expected order of a prime-order cyclic index `(CFSGIndex.cyclic p hp)`. -/
@[simp, grind =] theorem expectedOrder_cyclic (p : ℕ) (hp : p.Prime) :
    (cyclic p hp).expectedOrder = p := rfl

/-- Expected order of an alternating index `(CFSGIndex.alternating n hn)`. -/
@[simp, grind =] theorem expectedOrder_alternating (n : ℕ) (hn : 5 ≤ n) :
    (alternating n hn).expectedOrder = n.factorial / 2 := rfl

/-- Expected order of a Lie-type index `(CFSGIndex.lie d)`. -/
@[simp, grind =] theorem expectedOrder_lie (d : ValidLieTypeIndex) :
    (lie d).expectedOrder = d.expectedOrder := rfl

/-- Expected order of a sporadic index `(CFSGIndex.sporadic s)`. -/
@[simp, grind =] theorem expectedOrder_sporadic (s : SporadicName) :
    (sporadic s).expectedOrder = s.expectedOrder := rfl

/-- Selector predicate identifying the prime-order cyclic family inside `TauCeti.CFSGIndex`. -/
def IsCyclicFamily : CFSGIndex → Prop
  | .cyclic _ _ => True
  | _ => False

/-- Definitional equality unfolding `TauCeti.CFSGIndex.IsCyclicFamily`. -/
theorem isCyclicFamily_def (i : CFSGIndex) :
    i.IsCyclicFamily = match i with | .cyclic _ _ => True | _ => False := rfl

/-- Characterization unfolding `TauCeti.CFSGIndex.IsCyclicFamily`. -/
@[simp, grind =] theorem isCyclicFamily_iff (i : CFSGIndex) :
    i.IsCyclicFamily ↔ match i with | .cyclic _ _ => True | _ => False := Iff.rfl

/-- Decidability of the prime-order cyclic family selector on `CFSGIndex`. -/
instance instDecidablePredIsCyclicFamily : DecidablePred IsCyclicFamily := fun i ↦ by
  cases i <;> rw [isCyclicFamily_iff] <;> infer_instance

/-- Positive witness for `CFSGIndex.IsCyclicFamily` (the prime-order cyclic index at $p = 2$). -/
theorem exists_isCyclicFamily : ∃ i : CFSGIndex, i.IsCyclicFamily :=
  ⟨.cyclic 2 Nat.prime_two, trivial⟩

/-- Negative witness for `CFSGIndex.IsCyclicFamily` (the alternating index of degree $5$). -/
theorem exists_not_isCyclicFamily : ∃ i : CFSGIndex, ¬ i.IsCyclicFamily :=
  ⟨.alternating 5 (by decide), by simp⟩

/-- Every non-cyclic classification index has expected order at least $60$. -/
theorem sixty_le_expectedOrder_of_not_isCyclicFamily {i : CFSGIndex}
    (hi : ¬ i.IsCyclicFamily) : 60 ≤ i.expectedOrder := by
  cases i with
  | cyclic p hp => exact False.elim (hi (by simp))
  | alternating n hn =>
    simp only [expectedOrder_alternating]
    have h120 := le_trans (by decide : 120 ≤ Nat.factorial 5) (Nat.factorial_le hn)
    omega
  | lie d => exact d.sixty_le_expectedOrder
  | sporadic s =>
    exact le_trans (by decide : 60 ≤ 7920) s.seven_thousand_nine_hundred_twenty_le_expectedOrder

/-- Every non-cyclic classification index has expected order divisible by $2$. -/
theorem two_dvd_expectedOrder_of_not_isCyclicFamily {i : CFSGIndex}
    (hi : ¬ i.IsCyclicFamily) : 2 ∣ i.expectedOrder := by
  cases i with
  | cyclic p hp => exact False.elim (hi (by simp))
  | alternating n hn =>
    simp only [expectedOrder_alternating]
    obtain ⟨k, hk⟩ : 24 ∣ n.factorial :=
      (by decide : 24 ∣ Nat.factorial 4).trans (Nat.factorial_dvd_factorial (by omega : 4 ≤ n))
    exact ⟨6 * k, by omega⟩
  | lie d => exact d.two_dvd_expectedOrder
  | sporadic s => exact even_iff_two_dvd.mp s.even_expectedOrder

/-- Every non-cyclic classification index has even expected order. -/
theorem even_expectedOrder_of_not_isCyclicFamily {i : CFSGIndex}
    (hi : ¬ i.IsCyclicFamily) : Even i.expectedOrder :=
  even_iff_two_dvd.mpr (i.two_dvd_expectedOrder_of_not_isCyclicFamily hi)

/-- Every classification index has strictly positive expected order. -/
theorem expectedOrder_pos (i : CFSGIndex) : 0 < i.expectedOrder := by
  cases i with
  | cyclic p hp => exact hp.pos
  | alternating n hn =>
    exact lt_of_lt_of_le (by decide : 0 < 60)
      ((alternating n hn).sixty_le_expectedOrder_of_not_isCyclicFamily (by simp))
  | lie d => exact lt_of_lt_of_le (by decide : 0 < 60) d.sixty_le_expectedOrder
  | sporadic s =>
    exact lt_of_lt_of_le (by decide : 0 < 7920)
      s.seven_thousand_nine_hundred_twenty_le_expectedOrder

/-- Every non-cyclic classification index has composite (non-prime) expected order. -/
theorem not_prime_expectedOrder_of_not_isCyclicFamily {i : CFSGIndex}
    (hi : ¬ i.IsCyclicFamily) : ¬ i.expectedOrder.Prime := fun hprime ↦ by
  have h2 := hprime.eq_one_or_self_of_dvd 2 (i.two_dvd_expectedOrder_of_not_isCyclicFamily hi)
  have h60 := i.sixty_le_expectedOrder_of_not_isCyclicFamily hi
  omega

/-- Unconditionally, the prime-order cyclic carrier `(CFSGIndex.cyclic p hp).Group` has exact
cardinality `(CFSGIndex.cyclic p hp).expectedOrder = p`. -/
theorem natCard_group_eq_expectedOrder_cyclic (p : ℕ) (hp : p.Prime) :
    Nat.card (CFSGIndex.cyclic p hp).Group = (CFSGIndex.cyclic p hp).expectedOrder :=
  natCard_cyclic p hp

/-- Unconditionally, the alternating carrier `(CFSGIndex.alternating n hn).Group` ($n \ge 5$) has
exact cardinality `(CFSGIndex.alternating n hn).expectedOrder = n.factorial / 2`. -/
theorem natCard_group_eq_expectedOrder_alternating (n : ℕ) (hn : 5 ≤ n) :
    Nat.card (CFSGIndex.alternating n hn).Group =
      (CFSGIndex.alternating n hn).expectedOrder := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  change Nat.card (alternatingGroup (Fin n)) = (CFSGIndex.alternating n hn).expectedOrder
  rw [nat_card_alternatingGroup, Nat.card_fin, expectedOrder_alternating]

/-- Unconditionally, the finitely presented Mathieu carrier `(CFSGIndex.sporadic .M11).Group` has
exact cardinality `(CFSGIndex.sporadic .M11).expectedOrder = 7920`. -/
theorem natCard_group_eq_expectedOrder_M11 :
    Nat.card (CFSGIndex.sporadic .M11).Group = (CFSGIndex.sporadic .M11).expectedOrder := by
  change Nat.card SporadicName.M11.Group = (CFSGIndex.sporadic .M11).expectedOrder
  rw [SporadicName.natCard_group_M11]; norm_num

end CFSGIndex

end TauCeti

end
