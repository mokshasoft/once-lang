{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.LinCore.VCode.Compile.SkipRegister where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Nat
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Empty
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Data.Sum.Base

-- Once.LinCore.VCode.Compile.SkipRegister.skip
d_skip_10 :: Integer -> Integer -> Integer
d_skip_10 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         ltInt (coe v1)
         (coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v0 (1 :: Integer)))
      (coe v1) (coe addInt (coe (1 :: Integer)) (coe v1))
-- Once.LinCore.VCode.Compile.SkipRegister.count
d_count_16 :: Integer -> Integer -> Integer
d_count_16 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v1)
         (coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v0 (1 :: Integer)))
      (coe v1) (coe addInt (coe (1 :: Integer)) (coe v1))
-- Once.LinCore.VCode.Compile.SkipRegister.Embed
d_Embed_30 a0 a1 a2 a3 = ()
data T_Embed_30
  = C_constructor_84 (Integer ->
                      Integer ->
                      MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
                      MAlonzo.Code.Data.Nat.Base.T__'8804'__22)
                     (Integer ->
                      Integer ->
                      MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
                      MAlonzo.Code.Data.Nat.Base.T__'8804'__22)
-- Once.LinCore.VCode.Compile.SkipRegister.Embed.inj
d_inj_66 ::
  T_Embed_30 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_inj_66 = erased
-- Once.LinCore.VCode.Compile.SkipRegister.Embed.reg
d_reg_70 ::
  T_Embed_30 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_reg_70 = erased
-- Once.LinCore.VCode.Compile.SkipRegister.Embed.bound
d_bound_76 ::
  T_Embed_30 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_bound_76 v0
  = case coe v0 of
      C_constructor_84 v3 v4 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.SkipRegister.Embed.inside
d_inside_82 ::
  T_Embed_30 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_inside_82 v0
  = case coe v0 of
      C_constructor_84 v3 v4 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.SkipRegister.same
d_same_92 :: Integer -> T_Embed_30
d_same_92 ~v0 = du_same_92
du_same_92 :: T_Embed_30
du_same_92
  = coe C_constructor_84 (\ v0 v1 v2 -> v2) (\ v0 v1 v2 -> v2)
-- Once.LinCore.VCode.Compile.SkipRegister.yes-b
d_yes'45'b_118 ::
  Bool -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_yes'45'b_118 = erased
-- Once.LinCore.VCode.Compile.SkipRegister.no-b
d_no'45'b_122 ::
  Bool ->
  (AgdaAny -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_no'45'b_122 = erased
-- Once.LinCore.VCode.Compile.SkipRegister.cases
d_cases_130 ::
  Integer -> Integer -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_cases_130 v0 v1
  = coe
      du_go_142 (coe v0) (coe v1)
      (coe
         ltInt (coe v1)
         (coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v0 (1 :: Integer)))
-- Once.LinCore.VCode.Compile.SkipRegister._.go
d_go_142 ::
  Integer ->
  Integer ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_go_142 v0 v1 v2 ~v3 = du_go_142 v0 v1 v2
du_go_142 ::
  Integer ->
  Integer -> Bool -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_go_142 v0 v1 v2
  = if coe v2
      then coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Data.Nat.Properties.du_'60''7495''8658''60'_2824
                   (coe v1))
                erased)
      else coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Data.Nat.Properties.du_'8814''8658''8805'_3044
                   (coe v1)
                   (coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v0 (1 :: Integer)))
                erased)
-- Once.LinCore.VCode.Compile.SkipRegister.counts
d_counts_154 ::
  Integer -> Integer -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_counts_154 v0 v1
  = coe
      du_go_166
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v1)
         (coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v0 (1 :: Integer)))
-- Once.LinCore.VCode.Compile.SkipRegister._.go
d_go_166 ::
  Integer ->
  Integer -> Bool -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_go_166 ~v0 ~v1 v2 = du_go_166 v2
du_go_166 :: Bool -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_go_166 v0
  = if coe v0
      then coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 erased
      else coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
-- Once.LinCore.VCode.Compile.SkipRegister.count-≥
d_count'45''8805'_172 ::
  Integer -> Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_count'45''8805'_172 v0 v1
  = coe du_at_182 (coe v1) (coe d_counts_154 (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.SkipRegister._.at
d_at_182 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_at_182 ~v0 v1 v2 = du_at_182 v1 v2
du_at_182 ::
  Integer ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_at_182 v0 v1
  = case coe v1 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v2
        -> coe
             MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900 (coe v0)
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v2
        -> coe
             MAlonzo.Code.Data.Nat.Properties.d_n'8804'1'43'n_2988 (coe v0)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.SkipRegister.count-past
d_count'45'past_196 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_count'45'past_196 = erased
-- Once.LinCore.VCode.Compile.SkipRegister.up
d_up_212 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_up_212 v0 ~v1 v2 = du_up_212 v0 v2
du_up_212 ::
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_up_212 v0 v1
  = case coe v0 of
      0 -> coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26
      _ -> coe MAlonzo.Code.Data.Nat.Base.C_s'8804's_34 v1
-- Once.LinCore.VCode.Compile.SkipRegister.skips
d_skips_222 :: Integer -> T_Embed_30
d_skips_222 v0
  = coe
      C_constructor_84
      (\ v1 v2 v3 ->
         coe
           du_bound'8242'_320 (coe v0) (coe v1) (coe v3)
           (coe d_cases_130 (coe v0) (coe v2)))
      (\ v1 v2 v3 ->
         coe
           du_inside'8242'_364 (coe v0) (coe v2) (coe v3)
           (coe d_cases_130 (coe v0) (coe v1)))
-- Once.LinCore.VCode.Compile.SkipRegister._.C
d_C_230 :: Integer -> Integer -> ()
d_C_230 = erased
-- Once.LinCore.VCode.Compile.SkipRegister._.inj′
d_inj'8242'_238 ::
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_inj'8242'_238 = erased
-- Once.LinCore.VCode.Compile.SkipRegister._.reg′
d_reg'8242'_294 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_reg'8242'_294 = erased
-- Once.LinCore.VCode.Compile.SkipRegister._.bound′
d_bound'8242'_320 ::
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_bound'8242'_320 v0 v1 ~v2 v3 v4 = du_bound'8242'_320 v0 v1 v3 v4
du_bound'8242'_320 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_bound'8242'_320 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4
        -> coe
             seq (coe v4)
             (coe
                MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
                (coe
                   MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_x'8851'y'8804'x_2924
                   (coe
                      MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962)
                   (coe MAlonzo.Code.Data.Nat.Properties.d_'8851''45'operator_4580)
                   (coe v1) (coe v0))
                (coe
                   du_low_348 (coe v2)
                   (coe
                      MAlonzo.Code.Data.Nat.Properties.d_'8804''45'total_2928 (coe v1)
                      (coe
                         MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v0 (1 :: Integer)))))
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
                    (coe
                       MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_x'8851'y'8804'y_2950
                       (coe
                          MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962)
                       (coe MAlonzo.Code.Data.Nat.Properties.d_'8851''45'operator_4580)
                       (coe v1) (coe v0))
                    (coe du_up_212 (coe v0) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.SkipRegister._._.low
d_low_348 ::
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_low_348 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 = du_low_348 v3 v6
du_low_348 ::
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_low_348 v0 v1
  = case coe v1 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v2 -> coe v0
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v2
        -> coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.SkipRegister._.inside′
d_inside'8242'_364 ::
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_inside'8242'_364 v0 ~v1 v2 v3 v4
  = du_inside'8242'_364 v0 v2 v3 v4
du_inside'8242'_364 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_inside'8242'_364 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4
        -> coe
             seq (coe v4)
             (coe
                MAlonzo.Code.Data.Nat.Properties.du_'60''45''8804''45'trans_3134
                (coe v2) (coe d_count'45''8805'_172 (coe v0) (coe v1)))
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
        -> coe
             seq (coe v4) (coe MAlonzo.Code.Data.Nat.Base.C_s'8804's_34 v2)
      _ -> MAlonzo.RTE.mazUnreachableError
