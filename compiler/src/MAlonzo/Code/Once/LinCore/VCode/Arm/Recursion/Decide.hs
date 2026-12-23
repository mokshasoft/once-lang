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

module MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Decide where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Membership.Propositional.Properties
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties

-- Once.LinCore.VCode.Arm.Recursion.Decide.∧-l
d_'8743''45'l_16 ::
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'l_16 = erased
-- Once.LinCore.VCode.Arm.Recursion.Decide.∧-r
d_'8743''45'r_22 ::
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'r_22 = erased
-- Once.LinCore.VCode.Arm.Recursion.Decide.∨-r
d_'8744''45'r_30 ::
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8744''45'r_30 = erased
-- Once.LinCore.VCode.Arm.Recursion.Decide.tf
d_tf_36 ::
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_tf_36 = erased
-- Once.LinCore.VCode.Arm.Recursion.Decide.not-t
d_not'45't_40 ::
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_not'45't_40 = erased
-- Once.LinCore.VCode.Arm.Recursion.Decide.neq?
d_neq'63'_42 :: Integer -> Integer -> Bool
d_neq'63'_42 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d_not_22 (coe eqInt (coe v0) (coe v1))
-- Once.LinCore.VCode.Arm.Recursion.Decide.neq-ok
d_neq'45'ok_52 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_neq'45'ok_52 = erased
-- Once.LinCore.VCode.Arm.Recursion.Decide._.by
d_by_64 ::
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_by_64 = erased
-- Once.LinCore.VCode.Arm.Recursion.Decide.eq-ok
d_eq'45'ok_70 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_eq'45'ok_70 = erased
-- Once.LinCore.VCode.Arm.Recursion.Decide.le-ok
d_le'45'ok_82 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_le'45'ok_82 v0 ~v1 ~v2 = du_le'45'ok_82 v0
du_le'45'ok_82 ::
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_le'45'ok_82 v0
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'8804''7495''8658''8804'_2854
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Decide.lt-ok
d_lt'45'ok_94 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_lt'45'ok_94 v0 ~v1 ~v2 = du_lt'45'ok_94 v0
du_lt'45'ok_94 ::
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_lt'45'ok_94 v0
  = coe du_le'45'ok_82 (coe addInt (coe (1 :: Integer)) (coe v0))
-- Once.LinCore.VCode.Arm.Recursion.Decide.allB
d_allB_104 :: () -> (AgdaAny -> Bool) -> [AgdaAny] -> Bool
d_allB_104 ~v0 v1 v2 = du_allB_104 v1 v2
du_allB_104 :: (AgdaAny -> Bool) -> [AgdaAny] -> Bool
du_allB_104 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24 (coe v0 v2)
             (coe du_allB_104 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.Decide.all-ok
d_all'45'ok_124 ::
  () ->
  (AgdaAny -> ()) ->
  (AgdaAny -> Bool) ->
  (AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  [AgdaAny] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_all'45'ok_124 ~v0 ~v1 ~v2 v3 v4 ~v5 = du_all'45'ok_124 v3 v4
du_all'45'ok_124 ::
  (AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  [AgdaAny] -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_all'45'ok_124 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
             (coe v0 v2 erased) (coe du_all'45'ok_124 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.Decide.all-true
d_all'45'true_150 ::
  () ->
  (AgdaAny -> Bool) ->
  [AgdaAny] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_all'45'true_150 ~v0 ~v1 = du_all'45'true_150
du_all'45'true_150 ::
  [AgdaAny] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_all'45'true_150 v0 v1
  = coe du_all'45'ok_124 (coe (\ v2 v3 -> v3)) v0
-- Once.LinCore.VCode.Arm.Recursion.Decide.notIn?
d_notIn'63'_158 :: Integer -> [Integer] -> Bool
d_notIn'63'_158 v0 = coe du_allB_104 (coe d_neq'63'_42 (coe v0))
-- Once.LinCore.VCode.Arm.Recursion.Decide.notIn-ok
d_notIn'45'ok_166 ::
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_notIn'45'ok_166 = erased
-- Once.LinCore.VCode.Arm.Recursion.Decide.rdAll
d_rdAll_190 ::
  () ->
  (AgdaAny -> [Integer]) -> (Integer -> Bool) -> [AgdaAny] -> Bool
d_rdAll_190 ~v0 v1 v2 v3 = du_rdAll_190 v1 v2 v3
du_rdAll_190 ::
  (AgdaAny -> [Integer]) -> (Integer -> Bool) -> [AgdaAny] -> Bool
du_rdAll_190 v0 v1 v2
  = coe
      du_allB_104 (coe v1)
      (coe
         MAlonzo.Code.Data.List.Base.du_concatMap_246 (coe v0) (coe v2))
-- Once.LinCore.VCode.Arm.Recursion.Decide.all-∈
d_all'45''8712'_204 ::
  (Integer -> Bool) ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_all'45''8712'_204 = erased
-- Once.LinCore.VCode.Arm.Recursion.Decide.any-cm
d_any'45'cm_234 ::
  () ->
  (AgdaAny -> [Integer]) ->
  [AgdaAny] ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_any'45'cm_234 ~v0 v1 v2 ~v3 v4 = du_any'45'cm_234 v1 v2 v4
du_any'45'cm_234 ::
  (AgdaAny -> [Integer]) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_any'45'cm_234 v0 v1 v2
  = case coe v1 of
      (:) v3 v4
        -> case coe v2 of
             MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 v7
               -> coe
                    MAlonzo.Code.Data.List.Membership.Propositional.Properties.du_'8712''45''43''43''8314''737'_194
                    (coe v0 v3) v7
             MAlonzo.Code.Data.List.Relation.Unary.Any.C_there_54 v7
               -> coe
                    MAlonzo.Code.Data.List.Membership.Propositional.Properties.du_'8712''45''43''43''8314''691'_200
                    (coe v0 v3)
                    (coe
                       MAlonzo.Code.Data.List.Base.du_concatMap_246 (coe v0) (coe v4))
                    (coe du_any'45'cm_234 (coe v0) (coe v4) (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.Decide.rd-ok
d_rd'45'ok_264 ::
  () ->
  (AgdaAny -> [Integer]) ->
  (Integer -> Bool) ->
  [AgdaAny] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rd'45'ok_264 = erased
-- Once.LinCore.VCode.Arm.Recursion.Decide.one?
d_one'63'_276 :: [Integer] -> Bool
d_one'63'_276 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         (:) v2 v3
           -> case coe v3 of
                [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Decide.one-ok
d_one'45'ok_282 ::
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_one'45'ok_282 v0 ~v1 = du_one'45'ok_282 v0
du_one'45'ok_282 ::
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_one'45'ok_282 v0
  = case coe v0 of
      (:) v1 v2
        -> coe
             seq (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) erased)
      _ -> MAlonzo.RTE.mazUnreachableError
