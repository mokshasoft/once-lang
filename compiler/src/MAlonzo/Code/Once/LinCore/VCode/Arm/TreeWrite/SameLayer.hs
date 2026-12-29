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

module MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.SameLayer where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Arm.TreeWrite.SameLayer._.LF
d_LF_30 a0 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.SameLayer.eqF?
d_eqF'63'_52 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_eqF'63'_52 ~v0 v1 v2 = du_eqF'63'_52 v1 v2
du_eqF'63'_52 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
du_eqF'63'_52 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
                  -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 erased
                _ -> coe v2
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                  -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 erased
                _ -> coe v2
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kzero_142
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kzero_142
                  -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 erased
                _ -> coe v2
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v3
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                  -> case coe v1 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v4
                         -> case coe v4 of
                              MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                                -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 erased
                              _ -> coe v2
                       _ -> coe v2
                MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_float_52
                  -> case coe v1 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v4
                         -> case coe v4 of
                              MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_float_52
                                -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 erased
                              _ -> coe v2
                       _ -> coe v2
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kμ_146 v3
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kμ_146 v4
                  -> coe
                       MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                       (coe du_eqF'63'_52 (coe v3) (coe v4))
                       (coe
                          (\ v5 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 erased))
                _ -> coe v2
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v3 v4
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v5 v6
                  -> coe
                       MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                       (coe du_eqF'63'_52 (coe v3) (coe v5))
                       (coe
                          (\ v7 ->
                             coe
                               MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                               (coe du_eqF'63'_52 (coe v4) (coe v6))
                               (coe
                                  (\ v8 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 erased))))
                _ -> coe v2
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v3 v4
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v5 v6
                  -> coe
                       MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                       (coe du_eqF'63'_52 (coe v3) (coe v5))
                       (coe
                          (\ v7 ->
                             coe
                               MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                               (coe du_eqF'63'_52 (coe v4) (coe v6))
                               (coe
                                  (\ v8 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 erased))))
                _ -> coe v2
         _ -> MAlonzo.RTE.mazUnreachableError)
