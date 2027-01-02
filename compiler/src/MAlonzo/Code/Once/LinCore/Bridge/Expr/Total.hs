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

module MAlonzo.Code.Once.LinCore.Bridge.Expr.Total where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Data.Fin.Base
import qualified MAlonzo.Code.Once.Spec.Grade
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.Bridge.Expr.Total.Total
d_Total_12 a0 a1 = ()
data T_Total_12
  = C_t'45'unit_16 | C_t'45'void_18 | C_t'45'int_20 |
    C_t'45'float_22 | C_t'45'var_26 | C_t'45'μ_30 |
    C_t'45''42'_36 T_Total_12 T_Total_12 |
    C_t'45''43'_42 T_Total_12 T_Total_12 | C_t'45'act_50 |
    C_t'45'eff_58 | C_t'45'ν_62
-- Once.LinCore.Bridge.Expr.Total.both
d_both_72 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  () ->
  (T_Total_12 -> T_Total_12 -> AgdaAny) ->
  Maybe T_Total_12 -> Maybe T_Total_12 -> Maybe AgdaAny
d_both_72 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_both_72 v4 v5 v6
du_both_72 ::
  (T_Total_12 -> T_Total_12 -> AgdaAny) ->
  Maybe T_Total_12 -> Maybe T_Total_12 -> Maybe AgdaAny
du_both_72 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v0 v3 v4)
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.Total.total?
d_total'63'_90 ::
  Integer -> MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> Maybe T_Total_12
d_total'63'_90 ~v0 v1 = du_total'63'_90 v1
du_total'63'_90 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> Maybe T_Total_12
du_total'63'_90 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Type.C_var_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_t'45'var_26)
      MAlonzo.Code.Once.Spec.Type.C_Unit_18
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_t'45'unit_16)
      MAlonzo.Code.Once.Spec.Type.C_Void_20
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_t'45'void_18)
      MAlonzo.Code.Once.Spec.Type.C__'42'__22 v1 v2
        -> coe
             du_both_72 (coe C_t'45''42'_36) (coe du_total'63'_90 (coe v1))
             (coe du_total'63'_90 (coe v2))
      MAlonzo.Code.Once.Spec.Type.C__'43'__24 v1 v2
        -> coe
             du_both_72 (coe C_t'45''43'_42) (coe du_total'63'_90 (coe v1))
             (coe du_total'63'_90 (coe v2))
      MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v1 v2 v3
        -> case coe v2 of
             MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v4 v5
               -> case coe v5 of
                    MAlonzo.Code.Once.Spec.Grade.C_fin_42 v6
                      -> case coe v6 of
                           MAlonzo.Code.Once.Spec.Grade.C_pure'7584'_36
                             -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                           MAlonzo.Code.Once.Spec.Grade.C_act'7584'_38
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_t'45'act_50)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Once.Spec.Grade.C_eff_44
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_t'45'eff_58)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Type.C_μ_28 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_t'45'μ_30)
      MAlonzo.Code.Once.Spec.Type.C_ν_30 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Once.Spec.Grade.C_pure'7584'_36
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             MAlonzo.Code.Once.Spec.Grade.C_act'7584'_38
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_t'45'ν_62)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Type.C_Int_32
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_t'45'int_20)
      MAlonzo.Code.Once.Spec.Type.C_Float_34
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_t'45'float_22)
      _ -> MAlonzo.RTE.mazUnreachableError
