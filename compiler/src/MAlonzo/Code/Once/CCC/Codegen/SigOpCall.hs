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

module MAlonzo.Code.Once.CCC.Codegen.SigOpCall where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.CCC.Codegen.SigOpCall.block-answer
d_block'45'answer_10 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Bool
d_block'45'answer_10 ~v0 v1 = du_block'45'answer_10 v1
du_block'45'answer_10 ::
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Bool
du_block'45'answer_10 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v3 v4
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v3 v4
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.SigOpCall.Lower.sigop-code
d_sigop'45'code_26 ::
  () ->
  (MAlonzo.Code.Agda.Builtin.String.T_String_6 -> AgdaAny) ->
  (Bool -> [AgdaAny]) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Bool -> MAlonzo.Code.Agda.Builtin.String.T_String_6 -> [AgdaAny]
d_sigop'45'code_26 ~v0 v1 v2 ~v3 ~v4 ~v5 v6 v7 v8
  = du_sigop'45'code_26 v1 v2 v6 v7 v8
du_sigop'45'code_26 ::
  (MAlonzo.Code.Agda.Builtin.String.T_String_6 -> AgdaAny) ->
  (Bool -> [AgdaAny]) ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Bool -> MAlonzo.Code.Agda.Builtin.String.T_String_6 -> [AgdaAny]
du_sigop'45'code_26 v0 v1 v2 v3 v4
  = case coe v2 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0 v4)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v5
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v1 v3)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0 v4)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.SigOpCall.Lower.sigop-code-int
d_sigop'45'code'45'int_46 ::
  () ->
  (MAlonzo.Code.Agda.Builtin.String.T_String_6 -> AgdaAny) ->
  (Bool -> [AgdaAny]) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.SigOp.Info.T_Internal_224 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'code'45'int_46 = erased
-- Once.CCC.Codegen.SigOpCall.Lower.sigop-code-ext
d_sigop'45'code'45'ext_66 ::
  () ->
  (MAlonzo.Code.Agda.Builtin.String.T_String_6 -> AgdaAny) ->
  (Bool -> [AgdaAny]) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.SigOp.Info.T_External_250 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'code'45'ext_66 = erased
