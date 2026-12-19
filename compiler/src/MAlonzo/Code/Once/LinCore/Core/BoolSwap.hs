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

module MAlonzo.Code.Once.LinCore.Core.BoolSwap where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.Core.BoolSwap._.Cx
d_Cx_42 a0 = ()
-- Once.LinCore.Core.BoolSwap._.LTy
d_LTy_76 a0 = ()
-- Once.LinCore.Core.BoolSwap._.Tm
d_Tm_106 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.Core.BoolSwap.IsInr
d_IsInr_782 a0 a1 a2 a3 a4 a5 = ()
data T_IsInr_782 = C_is'45'inr_792
-- Once.LinCore.Core.BoolSwap.IsInl
d_IsInl_802 a0 a1 a2 a3 a4 a5 = ()
data T_IsInl_802 = C_is'45'inl_812
-- Once.LinCore.Core.BoolSwap.SwapV
d_SwapV_824 a0 a1 a2 a3 a4 a5 a6 a7 = ()
data T_SwapV_824 = C_sw_834 T_IsInr_782 T_IsInl_802 | C_nsw_846
-- Once.LinCore.Core.BoolSwap.isInr?
d_isInr'63'_858 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_IsInr_782
d_isInr'63'_858 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_isInr'63'_858 v4 v5
du_isInr'63'_858 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_IsInr_782
du_isInr'63'_858 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v6 v7
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_is'45'inr_792)
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.Core.BoolSwap.isInl?
d_isInl'63'_872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_IsInl_802
d_isInl'63'_872 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_isInl'63'_872 v4 v5
du_isInl'63'_872 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_IsInl_802
du_isInl'63'_872 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v6 v7
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_is'45'inl_812)
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.Core.BoolSwap.isOne
d_isOne_878 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isOne_878 ~v0 v1 = du_isOne_878 v1
du_isOne_878 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
du_isOne_878 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182
           -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 erased
         _ -> coe v1)
-- Once.LinCore.Core.BoolSwap.isBool
d_isBool_884 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isBool_884 ~v0 v1 = du_isBool_884 v1
du_isBool_884 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
du_isBool_884 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182
                  -> case coe v3 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182
                         -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 erased
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.Core.BoolSwap.swT
d_swT_902 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_IsInr_782 ->
  Maybe T_IsInl_802 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_SwapV_824
d_swT_902 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10 v11 v12
  = du_swT_902 v8 v9 v10 v11 v12
du_swT_902 ::
  Maybe T_IsInr_782 ->
  Maybe T_IsInl_802 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_SwapV_824
du_swT_902 v0 v1 v2 v3 v4
  = let v5 = coe C_nsw_846 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
           -> case coe v1 of
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
                  -> case coe v2 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
                         -> case coe v3 of
                              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v9
                                -> case coe v4 of
                                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
                                       -> coe C_sw_834 v6 v7
                                     _ -> coe v5
                              _ -> coe v5
                       _ -> coe v5
                _ -> coe v5
         _ -> coe v5)
-- Once.LinCore.Core.BoolSwap.swapV
d_swapV_932 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_SwapV_824
d_swapV_932 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7
  = du_swapV_932 v3 v4 v5 v6 v7
du_swapV_932 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_SwapV_824
du_swapV_932 v0 v1 v2 v3 v4
  = coe
      du_swT_902 (coe du_isInr'63'_858 (coe v2) (coe v3))
      (coe du_isInl'63'_872 (coe v2) (coe v4))
      (coe du_isOne_878 (coe v0)) (coe du_isOne_878 (coe v1))
      (coe du_isBool_884 (coe v2))
-- Once.LinCore.Core.BoolSwap.isSwap
d_isSwap_958 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_SwapV_824 -> Bool
d_isSwap_958 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 = du_isSwap_958 v8
du_isSwap_958 :: T_SwapV_824 -> Bool
du_isSwap_958 v0
  = case coe v0 of
      C_sw_834 v3 v4 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_nsw_846 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.BoolSwap.bswap
d_bswap_964 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_bswap_964 ~v0 ~v1 = du_bswap_964
du_bswap_964 :: MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_bswap_964
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948)
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940)
