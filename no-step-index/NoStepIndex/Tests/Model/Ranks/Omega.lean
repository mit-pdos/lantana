module

public import NoStepIndex.Model.Inv.Ordinals

/-! # The limit rank `ω`

Facts at the limit rank `ω` of the ordinals that the tests use: a finite rank is below
`Rank.succ ω`, and an existential over unbounded finite ranks has the rank `ω` (`hasRank_exists`),
which instance search does not find. -/

@[expose] public section

namespace NoStepIndex
namespace Tests.Model.Ranks.Omega
open Iris Iris.BI
open Ordinals Ordinals.Ordinal

universe w v

theorem ofNat_lt_succ_omega (n : Nat) : (ofNat n : Ordinal.{w}) < Rank.succ ω :=
  Std.lt_trans (ofNat_lt_omega n) (Rank.lt_succ ω)

variable {B : Type v} [UCMRA B] {GF : Type (max (w + 1) v) → Type (max (w + 1) v)}
  [∀ X, UCMRA (GF X)]

theorem hasRank_exists {Ψ : Nat → IProp Ordinal.{w} B GF}
    [∀ n, HasRank (Ψ n) (Rank.succ (ofNat n))] : HasRank iprop(∃ n, Ψ n) ω :=
  ⟨Fits.exists fun n => HasRank.fits_of_le (Rank.succ_le_of_lt (ofNat_lt_omega n))⟩

end Tests.Model.Ranks.Omega
end NoStepIndex

end
