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

module MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Walked where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Empty
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional
import qualified MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.Properties
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Maybe.Base

-- Once.LinCore.VCode.Arm.TreeWrite.Walked.self≡ᵇ
d_self'8801''7495'_14 ::
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_self'8801''7495'_14 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Walked.≡ᵇ-eq
d_'8801''7495''45'eq_22 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8801''7495''45'eq_22 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Walked.≢-ᵇ
d_'8802''45''7495'_34 ::
  Integer ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8802''45''7495'_34 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Walked._.go
d_go_48 ::
  Integer ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_48 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Walked.PW
d_PW_58 a0 a1 a2 a3 = ()
data T_PW_58 = C_pw'91''93'_64 | C_pw'8759'_74 AgdaAny T_PW_58
-- Once.LinCore.VCode.Arm.TreeWrite.Walked._.find
d_find_84 ::
  () -> AgdaAny -> [Integer] -> [AgdaAny] -> Integer -> AgdaAny
d_find_84 ~v0 v1 v2 v3 v4 = du_find_84 v1 v2 v3 v4
du_find_84 ::
  AgdaAny -> [Integer] -> [AgdaAny] -> Integer -> AgdaAny
du_find_84 v0 v1 v2 v3
  = case coe v1 of
      [] -> coe v0
      (:) v4 v5
        -> case coe v2 of
             [] -> coe v0
             (:) v6 v7
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v3) (coe v4)) (coe v6)
                    (coe du_find_84 (coe v0) (coe v5) (coe v7) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.Walked._.walk
d_walk_104 ::
  () -> AgdaAny -> [Integer] -> [AgdaAny] -> [Integer] -> [AgdaAny]
d_walk_104 ~v0 v1 v2 v3 v4 = du_walk_104 v1 v2 v3 v4
du_walk_104 ::
  AgdaAny -> [Integer] -> [AgdaAny] -> [Integer] -> [AgdaAny]
du_walk_104 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du_map_22
      (coe du_find_84 (coe v0) (coe v1) (coe v2)) (coe v3)
-- Once.LinCore.VCode.Arm.TreeWrite.Walked._.find-skip
d_find'45'skip_122 ::
  () ->
  AgdaAny ->
  Integer ->
  AgdaAny ->
  [Integer] ->
  [AgdaAny] ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_find'45'skip_122 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Walked._.map-skip
d_map'45'skip_150 ::
  () ->
  AgdaAny ->
  Integer ->
  AgdaAny ->
  [Integer] ->
  [AgdaAny] ->
  [Integer] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_map'45'skip_150 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Walked._.find-self
d_find'45'self_172 ::
  () ->
  AgdaAny ->
  [Integer] ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_find'45'self_172 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Walked._.walk-↭
d_walk'45''8621'_196 ::
  () ->
  AgdaAny ->
  [Integer] ->
  [AgdaAny] ->
  [Integer] ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.T__'8621'__34 ->
  MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.T__'8621'__34
d_walk'45''8621'_196 ~v0 v1 v2 v3 v4 ~v5 ~v6 v7
  = du_walk'45''8621'_196 v1 v2 v3 v4 v7
du_walk'45''8621'_196 ::
  AgdaAny ->
  [Integer] ->
  [AgdaAny] ->
  [Integer] ->
  MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.T__'8621'__34 ->
  MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.T__'8621'__34
du_walk'45''8621'_196 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.du_'8621''45'trans_84
      (coe du_walk_104 (coe v0) (coe v1) (coe v2) (coe v3))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe du_find_84 (coe v0) (coe v1) (coe v2)) (coe v1))
      (coe
         MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.Properties.du_map'8314'_294
         (coe du_find_84 (coe v0) (coe v1) (coe v2)) (coe v3) (coe v1)
         (coe v4))
      (coe
         MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.du_'8621''45'reflexive_62)
-- Once.LinCore.VCode.Arm.TreeWrite.Walked._.pw-find
d_pw'45'find_218 ::
  () ->
  AgdaAny ->
  (Integer -> AgdaAny -> ()) ->
  [Integer] ->
  [AgdaAny] ->
  Integer ->
  T_PW_58 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny
d_pw'45'find_218 ~v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_pw'45'find_218 v1 v3 v4 v5 v6 v7
du_pw'45'find_218 ::
  AgdaAny ->
  [Integer] ->
  [AgdaAny] ->
  Integer ->
  T_PW_58 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny
du_pw'45'find_218 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      C_pw'8759'_74 v10 v11
        -> case coe v1 of
             (:) v12 v13
               -> case coe v2 of
                    (:) v14 v15
                      -> case coe v5 of
                           MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 v18 -> coe v10
                           MAlonzo.Code.Data.List.Relation.Unary.Any.C_there_54 v18
                             -> coe
                                  du_pw'45'go_234 (coe v0) (coe v13) (coe v15) (coe v3) (coe v10)
                                  (coe v11) (coe v18) (coe eqInt (coe v3) (coe v12))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.Walked._.pw-go
d_pw'45'go_234 ::
  () ->
  AgdaAny ->
  (Integer -> AgdaAny -> ()) ->
  Integer ->
  AgdaAny ->
  [Integer] ->
  [AgdaAny] ->
  Integer ->
  AgdaAny ->
  T_PW_58 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_pw'45'go_234 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 v8 v9 v10 v11 ~v12
  = du_pw'45'go_234 v1 v5 v6 v7 v8 v9 v10 v11
du_pw'45'go_234 ::
  AgdaAny ->
  [Integer] ->
  [AgdaAny] ->
  Integer ->
  AgdaAny ->
  T_PW_58 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  Bool -> AgdaAny
du_pw'45'go_234 v0 v1 v2 v3 v4 v5 v6 v7
  = if coe v7
      then coe v4
      else coe
             du_pw'45'find_218 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
             (coe v6)
-- Once.LinCore.VCode.Arm.TreeWrite.Walked._.pw-walk
d_pw'45'walk_314 ::
  () ->
  AgdaAny ->
  (Integer -> AgdaAny -> ()) ->
  [Integer] ->
  [AgdaAny] ->
  [Integer] ->
  T_PW_58 ->
  (Integer ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  T_PW_58
d_pw'45'walk_314 ~v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_pw'45'walk_314 v1 v3 v4 v5 v6 v7
du_pw'45'walk_314 ::
  AgdaAny ->
  [Integer] ->
  [AgdaAny] ->
  [Integer] ->
  T_PW_58 ->
  (Integer ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  T_PW_58
du_pw'45'walk_314 v0 v1 v2 v3 v4 v5
  = case coe v3 of
      [] -> coe C_pw'91''93'_64
      (:) v6 v7
        -> coe
             C_pw'8759'_74
             (coe
                du_pw'45'find_218 (coe v0) (coe v1) (coe v2) (coe v6) (coe v4)
                (coe
                   v5 v6
                   (coe MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 erased)))
             (coe
                du_pw'45'walk_314 (coe v0) (coe v1) (coe v2) (coe v7) (coe v4)
                (coe
                   (\ v8 v9 ->
                      coe
                        v5 v8
                        (coe MAlonzo.Code.Data.List.Relation.Unary.Any.C_there_54 v9))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.Walked.wks
d_wks_332 :: () -> [Integer] -> [Integer] -> [AgdaAny] -> [AgdaAny]
d_wks_332 ~v0 v1 v2 v3 = du_wks_332 v1 v2 v3
du_wks_332 :: [Integer] -> [Integer] -> [AgdaAny] -> [AgdaAny]
du_wks_332 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4 -> coe du_walk_104 (coe v3) (coe v0) (coe v2) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.Walked.wks-↭
d_wks'45''8621'_356 ::
  () ->
  Integer ->
  [Integer] ->
  [Integer] ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.T__'8621'__34 ->
  MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.T__'8621'__34
d_wks'45''8621'_356 ~v0 v1 v2 v3 v4 ~v5 ~v6 v7
  = du_wks'45''8621'_356 v1 v2 v3 v4 v7
du_wks'45''8621'_356 ::
  Integer ->
  [Integer] ->
  [Integer] ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.T__'8621'__34 ->
  MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.T__'8621'__34
du_wks'45''8621'_356 v0 v1 v2 v3 v4
  = case coe v3 of
      (:) v5 v6
        -> coe
             du_walk'45''8621'_196 (coe v5)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v1))
             (coe v3) (coe v2) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.Walked.wks-pw
d_wks'45'pw_386 ::
  () ->
  (Integer -> AgdaAny -> ()) ->
  [Integer] ->
  [AgdaAny] ->
  [Integer] ->
  T_PW_58 ->
  (Integer ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  T_PW_58
d_wks'45'pw_386 ~v0 ~v1 v2 v3 v4 v5 v6
  = du_wks'45'pw_386 v2 v3 v4 v5 v6
du_wks'45'pw_386 ::
  [Integer] ->
  [AgdaAny] ->
  [Integer] ->
  T_PW_58 ->
  (Integer ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  T_PW_58
du_wks'45'pw_386 v0 v1 v2 v3 v4
  = case coe v1 of
      []
        -> case coe v2 of
             [] -> coe seq (coe v3) (coe C_pw'91''93'_64)
             (:) v5 v6
               -> coe
                    seq (coe v3) (coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12)
             _ -> MAlonzo.RTE.mazUnreachableError
      (:) v5 v6
        -> case coe v3 of
             C_pw'8759'_74 v11 v12
               -> coe
                    du_pw'45'walk_314 (coe v5) (coe v0) (coe v1) (coe v2)
                    (coe C_pw'8759'_74 v11 v12) (coe v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.Walked._.no∈
d_no'8712'_402 ::
  () ->
  (Integer -> AgdaAny -> ()) ->
  Integer ->
  [Integer] ->
  (Integer ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_no'8712'_402 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Walked.wks-self
d_wks'45'self_422 ::
  () ->
  [Integer] ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_wks'45'self_422 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Walked.uniq-map-inj
d_uniq'45'map'45'inj_448 ::
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_uniq'45'map'45'inj_448 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Walked.Inv.inv
d_inv_510 ::
  (Integer -> Integer) -> [Integer] -> Integer -> Integer
d_inv_510 v0 v1 v2
  = coe
      du_find_84 (coe v2)
      (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v1))
      (coe v1) (coe v2)
-- Once.LinCore.VCode.Arm.TreeWrite.Walked.Inv.pw-src
d_pw'45'src_522 ::
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  (Integer ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  T_PW_58
d_pw'45'src_522 ~v0 ~v1 v2 v3 = du_pw'45'src_522 v2 v3
du_pw'45'src_522 ::
  [Integer] ->
  (Integer ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  T_PW_58
du_pw'45'src_522 v0 v1
  = case coe v0 of
      [] -> coe C_pw'91''93'_64
      (:) v2 v3
        -> coe
             C_pw'8759'_74
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                (coe
                   v1 v2
                   (coe MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 erased)))
             (coe
                du_pw'45'src_522 (coe v3)
                (coe
                   (\ v4 v5 ->
                      coe
                        v1 v4
                        (coe MAlonzo.Code.Data.List.Relation.Unary.Any.C_there_54 v5))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.Walked.Inv.at
d_at_536 ::
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_at_536 v0 v1 v2 v3
  = coe
      du_pw'45'find_218 (coe v2)
      (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v1))
      (coe v1) (coe v2)
      (coe du_pw'45'src_522 (coe v1) (coe (\ v4 v5 -> v5))) (coe v3)
-- Once.LinCore.VCode.Arm.TreeWrite.Walked.Inv.src-inv
d_src'45'inv_546 ::
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_src'45'inv_546 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Walked.Inv.inv-in
d_inv'45'in_552 ::
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_inv'45'in_552 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
      (coe d_at_536 (coe v0) (coe v1) (coe v2) (coe v3))
-- Once.LinCore.VCode.Arm.TreeWrite.Walked.Inv.inv-src
d_inv'45'src_558 ::
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20 ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_inv'45'src_558 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Walked.Inv.inv-↭
d_inv'45''8621'_568 ::
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20 ->
  MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.T__'8621'__34 ->
  MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.T__'8621'__34
d_inv'45''8621'_568 v0 v1 ~v2 v3 = du_inv'45''8621'_568 v0 v1 v3
du_inv'45''8621'_568 ::
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.T__'8621'__34 ->
  MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.T__'8621'__34
du_inv'45''8621'_568 v0 v1 v2
  = coe
      MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.du_'8621''45'trans_84
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe d_inv_510 (coe v0) (coe v1)) (coe v1))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe d_inv_510 (coe v0) (coe v1))
         (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v1)))
      (coe
         MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.Properties.du_map'8314'_294
         (coe d_inv_510 (coe v0) (coe v1)) (coe v1)
         (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v1))
         (coe
            MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.du_'8621''45'sym_68
            (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v1))
            (coe v1) (coe v2)))
      (coe
         MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.du_'8621''45'reflexive_62)
-- Once.LinCore.VCode.Arm.TreeWrite.Walked.Inv._.go
d_go_582 ::
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20 ->
  MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.T__'8621'__34 ->
  [Integer] ->
  (Integer ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_582 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Walked.pw-zip
d_pw'45'zip_612 ::
  () ->
  (Integer -> AgdaAny -> ()) ->
  (Integer -> AgdaAny -> ()) ->
  (Integer -> Integer) ->
  [Integer] -> [AgdaAny] -> T_PW_58 -> T_PW_58 -> T_PW_58
d_pw'45'zip_612 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 v7
  = du_pw'45'zip_612 v4 v5 v6 v7
du_pw'45'zip_612 ::
  [Integer] -> [AgdaAny] -> T_PW_58 -> T_PW_58 -> T_PW_58
du_pw'45'zip_612 v0 v1 v2 v3
  = case coe v2 of
      C_pw'91''93'_64 -> coe seq (coe v3) (coe v2)
      C_pw'8759'_74 v8 v9
        -> case coe v0 of
             (:) v10 v11
               -> case coe v1 of
                    (:) v12 v13
                      -> case coe v3 of
                           C_pw'8759'_74 v18 v19
                             -> coe
                                  C_pw'8759'_74
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v8) (coe v18))
                                  (coe du_pw'45'zip_612 (coe v11) (coe v13) (coe v9) (coe v19))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.Walked.pw-∈
d_pw'45''8712'_634 ::
  () ->
  (Integer -> AgdaAny -> ()) ->
  [Integer] ->
  [AgdaAny] ->
  Integer ->
  T_PW_58 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pw'45''8712'_634 ~v0 ~v1 v2 v3 ~v4 v5 v6
  = du_pw'45''8712'_634 v2 v3 v5 v6
du_pw'45''8712'_634 ::
  [Integer] ->
  [AgdaAny] ->
  T_PW_58 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_pw'45''8712'_634 v0 v1 v2 v3
  = case coe v2 of
      C_pw'8759'_74 v8 v9
        -> case coe v0 of
             (:) v10 v11
               -> case coe v1 of
                    (:) v12 v13
                      -> case coe v3 of
                           MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 v16
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v12) (coe v8)
                           MAlonzo.Code.Data.List.Relation.Unary.Any.C_there_54 v16
                             -> coe du_pw'45''8712'_634 (coe v11) (coe v13) (coe v9) (coe v16)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.Walked.pw-in
d_pw'45'in_662 ::
  () ->
  (Integer -> AgdaAny -> ()) ->
  [Integer] ->
  [AgdaAny] ->
  [AgdaAny] ->
  (AgdaAny ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  T_PW_58 -> T_PW_58
d_pw'45'in_662 ~v0 ~v1 v2 v3 ~v4 v5 v6
  = du_pw'45'in_662 v2 v3 v5 v6
du_pw'45'in_662 ::
  [Integer] ->
  [AgdaAny] ->
  (AgdaAny ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  T_PW_58 -> T_PW_58
du_pw'45'in_662 v0 v1 v2 v3
  = case coe v3 of
      C_pw'91''93'_64 -> coe v3
      C_pw'8759'_74 v8 v9
        -> case coe v0 of
             (:) v10 v11
               -> case coe v1 of
                    (:) v12 v13
                      -> coe
                           C_pw'8759'_74
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v8)
                              (coe
                                 v2 v12
                                 (coe MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 erased)))
                           (coe
                              du_pw'45'in_662 (coe v11) (coe v13)
                              (coe
                                 (\ v14 v15 ->
                                    coe
                                      v2 v14
                                      (coe
                                         MAlonzo.Code.Data.List.Relation.Unary.Any.C_there_54 v15)))
                              (coe v9))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.Walked.remove
d_remove_674 :: Integer -> [Integer] -> Maybe [Integer]
d_remove_674 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v0) (coe v2))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3))
             (coe
                MAlonzo.Code.Data.Maybe.Base.du_map_64
                (coe MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2))
                (d_remove_674 (coe v0) (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.Walked.isPerm
d_isPerm_686 :: [Integer] -> [Integer] -> Bool
d_isPerm_686 v0 v1
  = case coe v0 of
      []
        -> case coe v1 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
             (:) v2 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      (:) v2 v3
        -> coe d_isPermM_688 (coe v3) (coe d_remove_674 (coe v2) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.Walked.isPermM
d_isPermM_688 :: [Integer] -> Maybe [Integer] -> Bool
d_isPermM_688 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe d_isPerm_686 (coe v0) (coe v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.Walked.map-just
d_map'45'just_712 ::
  Integer ->
  [Integer] ->
  Maybe [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_map'45'just_712 ~v0 ~v1 v2 ~v3 = du_map'45'just_712 v2
du_map'45'just_712 ::
  Maybe [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_map'45'just_712 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.Walked.remove-↭
d_remove'45''8621'_722 ::
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.T__'8621'__34
d_remove'45''8621'_722 v0 v1 ~v2 ~v3
  = du_remove'45''8621'_722 v0 v1
du_remove'45''8621'_722 ::
  Integer ->
  [Integer] ->
  MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.T__'8621'__34
du_remove'45''8621'_722 v0 v1
  = case coe v1 of
      (:) v2 v3
        -> coe
             du_by_740 (coe v0) (coe v2) (coe v3) (coe eqInt (coe v0) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.Walked._.by
d_by_740 ::
  Integer ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.T__'8621'__34
d_by_740 v0 v1 v2 ~v3 ~v4 v5 ~v6 = du_by_740 v0 v1 v2 v5
du_by_740 ::
  Integer ->
  Integer ->
  [Integer] ->
  Bool ->
  MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.T__'8621'__34
du_by_740 v0 v1 v2 v3
  = if coe v3
      then coe
             MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.du_'8621''45'refl_50
      else coe
             MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.du_'8621''45'trans_84
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1) (coe v2))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                      (coe du_map'45'just_712 (coe d_remove_674 (coe v0) (coe v2))))))
             (coe
                MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.C_prep_40
                (coe du_remove'45''8621'_722 (coe v0) (coe v2)))
             (coe
                MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.C_swap_46
                (coe
                   MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.du_'8621''45'refl_50))
-- Once.LinCore.VCode.Arm.TreeWrite.Walked._._.just-inj
d_just'45'inj_752 ::
  Integer ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_just'45'inj_752 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Walked.isPerm-sound
d_isPerm'45'sound_780 ::
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.T__'8621'__34
d_isPerm'45'sound_780 v0 v1 ~v2 = du_isPerm'45'sound_780 v0 v1
du_isPerm'45'sound_780 ::
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.T__'8621'__34
du_isPerm'45'sound_780 v0 v1
  = case coe v0 of
      []
        -> coe
             seq (coe v1)
             (coe
                MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.du_'8621''45'refl_50)
      (:) v2 v3
        -> coe
             du_go_796 (coe v2) (coe v3) (coe v1)
             (coe d_remove_674 (coe v2) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.Walked._.go
d_go_796 ::
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.T__'8621'__34
d_go_796 v0 v1 v2 ~v3 v4 ~v5 ~v6 = du_go_796 v0 v1 v2 v4
du_go_796 ::
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe [Integer] ->
  MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.T__'8621'__34
du_go_796 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe
             MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.du_'8621''45'trans_84
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v1))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v4))
             (coe
                MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.C_prep_40
                (coe du_isPerm'45'sound_780 (coe v1) (coe v4)))
             (coe
                MAlonzo.Code.Data.List.Relation.Binary.Permutation.Propositional.du_'8621''45'sym_68
                (coe v2)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v4))
                (coe du_remove'45''8621'_722 (coe v0) (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
