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

module MAlonzo.Code.Once.LinCore.VCode.Compile.PeelCall where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.PeelCall._.VBlock
d_VBlock_16 a0 a1 = ()
-- Once.LinCore.VCode.Compile.PeelCall._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Compile.PeelCall._.VFun
d_VFun_22 a0 a1 = ()
-- Once.LinCore.VCode.Compile.PeelCall._.VIns
d_VIns_26 a0 a1 = ()
-- Once.LinCore.VCode.Compile.PeelCall._.VBlock.body
d_body_226 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148
d_body_226 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_182 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VBlock.params
d_params_228 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 -> [AgdaAny]
d_params_228 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_180 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.blocks
d_blocks_244 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172]
d_blocks_244 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.entry
d_entry_246 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148
d_entry_246 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_210 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.frame
d_frame_248 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 -> Integer
d_frame_248 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_206 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.name
d_name_250 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_250 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_204 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.params
d_params_252 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 -> [AgdaAny]
d_params_252 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_208 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.retw
d_retw_254 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 -> Integer
d_retw_254 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_214 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall.mxL
d_mxL_310 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer
d_mxL_310 ~v0 = du_mxL_310
du_mxL_310 :: [Integer] -> Integer
du_mxL_310
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe MAlonzo.Code.Data.Nat.Base.d__'8852'__208)
      (coe (0 :: Integer))
-- Once.LinCore.VCode.Compile.PeelCall.mxC
d_mxC_312 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 -> Integer
d_mxC_312 ~v0 v1 = du_mxC_312 v1
du_mxC_312 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 -> Integer
du_mxC_312 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152 v1 v2
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8852'__208
             (coe
                du_mxL_310
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_318
                   (coe v1)))
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe
                   du_mxL_310
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_320
                      (coe v1)))
                (coe du_mxC_312 (coe v2)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_156 v1 v2
        -> coe du_mxL_310 v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe v1)
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe du_mxL_310 v3)
                (coe du_mxL_310 v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_166 v1
        -> coe du_mxL_310 v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_168
        -> coe (0 :: Integer)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.mxF
d_mxF_334 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 -> Integer
d_mxF_334 ~v0 v1 = du_mxF_334 v1
du_mxF_334 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 -> Integer
du_mxF_334 v0
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
      (coe
         du_mxL_310
         (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_208 (coe v0)))
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8852'__208
         (coe
            du_mxC_312
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_210 (coe v0)))
         (coe
            MAlonzo.Code.Data.List.Base.du_foldr_216
            (coe
               (\ v1 v2 ->
                  MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                    (coe
                       du_mxL_310
                       (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_180 (coe v1)))
                    (coe
                       MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                       (coe
                          du_mxC_312
                          (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_182 (coe v1)))
                       (coe v2))))
            (coe (0 :: Integer))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v0))))
-- Once.LinCore.VCode.Compile.PeelCall.sucM
d_sucM_342 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe Integer -> Maybe Integer
d_sucM_342 ~v0 v1 = du_sucM_342 v1
du_sucM_342 :: Maybe Integer -> Maybe Integer
du_sucM_342 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe addInt (coe (1 :: Integer)) (coe v1))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.idx
d_idx_346 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Maybe Integer
d_idx_346 ~v0 v1 v2 = du_idx_346 v1 v2
du_idx_346 :: [Integer] -> Integer -> Maybe Integer
du_idx_346 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v2) (coe v1))
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe (0 :: Integer)))
             (coe du_sucM_342 (coe du_idx_346 (coe v3) (coe v1)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.nth
d_nth_356 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Maybe Integer
d_nth_356 ~v0 v1 v2 = du_nth_356 v1 v2
du_nth_356 :: [Integer] -> Integer -> Maybe Integer
du_nth_356 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_nth_356 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.pureL
d_pureL_370 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_pureL_370 ~v0 v1 = du_pureL_370 v1
du_pureL_370 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_pureL_370 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.PeelCall.consI
d_consI_394 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consI_394 ~v0 v1 v2 = du_consI_394 v1 v2
du_consI_394 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consI_394 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v3))
                       (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.leafB
d_leafB_404 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_leafB_404 ~v0 v1 v2 = du_leafB_404 v1 v2
du_leafB_404 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_leafB_404 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152 v3 v4
           -> case coe v1 of
                _ | coe geqInt (coe v1) (coe (1 :: Integer)) ->
                    let v5 = subInt (coe v1) (coe (1 :: Integer)) in
                    coe
                      (coe
                         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                         (coe du_pureL_370 (coe v3))
                         (coe du_consI_394 (coe v3) (coe du_leafB_404 (coe v4) (coe v5)))
                         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
                _ -> coe v2
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_166 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v3))
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.PeelCall.Peel
d_Peel_420 a0 = ()
data T_Peel_420
  = C_pl_454 Integer Bool [Integer] [Integer] [Integer]
             [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] [Integer]
             Integer
-- Once.LinCore.VCode.Compile.PeelCall.Peel.ix
d_ix_438 :: T_Peel_420 -> Integer
d_ix_438 v0
  = case coe v0 of
      C_pl_454 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.zb
d_zb_440 :: T_Peel_420 -> Bool
d_zb_440 v0
  = case coe v0 of
      C_pl_454 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.prm
d_prm_442 :: T_Peel_420 -> [Integer]
d_prm_442 v0
  = case coe v0 of
      C_pl_454 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.bps
d_bps_444 :: T_Peel_420 -> [Integer]
d_bps_444 v0
  = case coe v0 of
      C_pl_454 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.bas
d_bas_446 :: T_Peel_420 -> [Integer]
d_bas_446 v0
  = case coe v0 of
      C_pl_454 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.body
d_body_448 ::
  T_Peel_420 -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_body_448 v0
  = case coe v0 of
      C_pl_454 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.res
d_res_450 :: T_Peel_420 -> [Integer]
d_res_450 v0
  = case coe v0 of
      C_pl_454 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.mx
d_mx_452 :: T_Peel_420 -> Integer
d_mx_452 v0
  = case coe v0 of
      C_pl_454 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.mkP
d_mkP_456 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Bool ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_Peel_420
d_mkP_456 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_mkP_456 v1 v2 v3 v4 v5 v6 v7
du_mkP_456 ::
  Integer ->
  Bool ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_Peel_420
du_mkP_456 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> case coe v7 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       C_pl_454 (coe v0) (coe v1) (coe v2) (coe v5) (coe v4) (coe v8)
                       (coe v9) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.sideP
d_sideP_486 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Bool ->
  [Integer] ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 ->
  Maybe T_Peel_420
d_sideP_486 ~v0 v1 v2 v3 v4 v5 v6 = du_sideP_486 v1 v2 v3 v4 v5 v6
du_sideP_486 ::
  Integer ->
  Bool ->
  [Integer] ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 ->
  Maybe T_Peel_420
du_sideP_486 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_184 v7 v8
               -> coe
                    du_mkP_456 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v7)
                    (coe du_leafB_404 (coe v8) (coe (4 :: Integer)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.orP
d_orP_512 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe T_Peel_420 -> Maybe T_Peel_420 -> Maybe T_Peel_420
d_orP_512 ~v0 v1 v2 = du_orP_512 v1 v2
du_orP_512 ::
  Maybe T_Peel_420 -> Maybe T_Peel_420 -> Maybe T_Peel_420
du_orP_512 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v0
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.ixP
d_ixP_520 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 ->
  Maybe Integer -> Maybe T_Peel_420
d_ixP_520 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_ixP_520 v1 v2 v3 v4 v5 v6 v7
du_ixP_520 ::
  [Integer] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 ->
  Maybe Integer -> Maybe T_Peel_420
du_ixP_520 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> coe
             du_orP_512
             (coe
                du_sideP_486 (coe v7)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10) (coe v0) (coe v1)
                (coe v2) (coe v4))
             (coe
                du_sideP_486 (coe v7)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v0) (coe v1)
                (coe v3) (coe v5))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.brtP
d_brtP_548 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  Maybe T_Peel_420
d_brtP_548 ~v0 v1 v2 v3 v4 = du_brtP_548 v1 v2 v3 v4
du_brtP_548 ::
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  Maybe T_Peel_420
du_brtP_548 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164 v5 v6 v7 v8 v9
           -> coe
                du_ixP_520 (coe v0) (coe v2) (coe v7) (coe v9)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_blockAt_616
                   (coe v1) (coe v6))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_blockAt_616
                   (coe v1) (coe v8))
                (coe du_idx_346 (coe v0) (coe v5))
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.PeelCall.selfC
d_selfC_574 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 -> Integer
d_selfC_574 ~v0 v1 v2 = du_selfC_574 v1 v2
du_selfC_574 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 -> Integer
du_selfC_574 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152 v2 v3
        -> let v4 = coe du_selfC_574 (coe v0) (coe v3) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v5 v6 v7
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions.du_eqName_214
                          (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v0))
                          (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v5)))
                       (coe
                          addInt (coe (1 :: Integer)) (coe du_selfC_574 (coe v0) (coe v3)))
                       (coe du_selfC_574 (coe v0) (coe v3))
                _ -> coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_156 v2 v3
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164 v2 v3 v4 v5 v6
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_166 v2
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_168
        -> coe (0 :: Integer)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.selfF
d_selfF_616 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 -> Integer
d_selfF_616 ~v0 v1 v2 = du_selfF_616 v1 v2
du_selfF_616 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 -> Integer
du_selfF_616 v0 v1
  = coe
      addInt
      (coe
         du_selfC_574 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_210 (coe v1)))
      (coe
         MAlonzo.Code.Data.List.Base.du_foldr_216
         (coe
            (\ v2 ->
               addInt
                 (coe
                    du_selfC_574 (coe v0)
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_182 (coe v2)))))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v1)))
-- Once.LinCore.VCode.Compile.PeelCall.twice
d_twice_626 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Integer -> Bool
d_twice_626 ~v0 v1 = du_twice_626 v1
du_twice_626 :: Integer -> Bool
du_twice_626 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         _ | coe geqInt (coe v0) (coe (2 :: Integer)) ->
             coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         1 -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.PeelCall.peelOf
d_peelOf_632 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  Maybe T_Peel_420
d_peelOf_632 ~v0 v1 v2 = du_peelOf_632 v1 v2
du_peelOf_632 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  Maybe T_Peel_420
du_peelOf_632 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_twice_626 (coe du_selfF_616 (coe v0) (coe v2)))
             (coe
                du_brtP_548
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_208 (coe v2))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v2))
                (coe du_mxF_334 (coe v2))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_210 (coe v2)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.findF
d_findF_640 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
d_findF_640 ~v0 v1 v2 = du_findF_640 v1 v2
du_findF_640 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
du_findF_640 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions.du_eqName_214
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_204 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v1)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2))
             (coe du_findF_640 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.renM
d_renM_650 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Integer -> Maybe Integer -> Integer
d_renM_650 ~v0 v1 v2 v3 = du_renM_650 v1 v2 v3
du_renM_650 :: Integer -> Integer -> Maybe Integer -> Integer
du_renM_650 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3 -> coe v3
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe addInt (coe v0) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.argAt
d_argAt_662 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Maybe Integer -> Maybe Integer
d_argAt_662 ~v0 v1 v2 = du_argAt_662 v1 v2
du_argAt_662 :: [Integer] -> Maybe Integer -> Maybe Integer
du_argAt_662 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe du_nth_356 (coe v0) (coe v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.ren
d_ren_670 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Integer -> Integer -> Integer
d_ren_670 ~v0 v1 v2 v3 v4 = du_ren_670 v1 v2 v3 v4
du_ren_670 ::
  [Integer] -> [Integer] -> Integer -> Integer -> Integer
du_ren_670 v0 v1 v2 v3
  = coe
      du_renM_650 (coe v2) (coe v3)
      (coe du_argAt_662 (coe v1) (coe du_idx_346 (coe v0) (coe v3)))
-- Once.LinCore.VCode.Compile.PeelCall.pre
d_pre_680 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148
d_pre_680 ~v0 v1 v2 = du_pre_680 v1 v2
du_pre_680 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148
du_pre_680 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152 (coe v2)
             (coe du_pre_680 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.St
d_St_690 a0 = ()
data T_St_690
  = C_st_704 Integer Integer
             [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172]
-- Once.LinCore.VCode.Compile.PeelCall.St.nx
d_nx_698 :: T_St_690 -> Integer
d_nx_698 v0
  = case coe v0 of
      C_st_704 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.St.n0
d_n0_700 :: T_St_690 -> Integer
d_n0_700 v0
  = case coe v0 of
      C_st_704 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.St.ex
d_ex_702 ::
  T_St_690 -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172]
d_ex_702 v0
  = case coe v0 of
      C_st_704 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.keep
d_keep_706 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_keep_706 ~v0 v1 v2 v3 v4 = du_keep_706 v1 v2 v3 v4
du_keep_706 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_keep_706 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v0)
                   (coe v1) (coe v2))
                (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.siteA
d_siteA_718 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  T_St_690 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  T_Peel_420 ->
  Maybe Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_siteA_718 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_siteA_718 v1 v2 v3 v4 v5 v6 v7
du_siteA_718 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  T_St_690 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  T_Peel_420 ->
  Maybe Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_siteA_718 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> case coe v3 of
             C_st_704 v8 v9 v10
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       C_st_704
                       (coe
                          addInt (coe addInt (coe (1 :: Integer)) (coe d_mx_452 (coe v5)))
                          (coe v8))
                       (coe v9)
                       (coe
                          MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v10)
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_184 (coe v2)
                                (coe v4))
                             (coe
                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_184
                                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v0)
                                         (coe v1) (coe v2))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_156
                                         (coe
                                            addInt
                                            (coe MAlonzo.Code.Data.List.Base.du_length_268 v10)
                                            (coe v9))
                                         (coe v2))))
                                (coe
                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_184
                                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                      (coe
                                         du_pre_680
                                         (coe
                                            MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                            (coe
                                               MAlonzo.Code.Data.List.Base.du_zipWith_104
                                               (coe
                                                  (\ v11 v12 ->
                                                     coe
                                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                                                       (coe
                                                          du_ren_670 (coe d_prm_442 (coe v5))
                                                          (coe v1) (coe v8) (coe v11))
                                                       (coe
                                                          du_ren_670 (coe d_prm_442 (coe v5))
                                                          (coe v1) (coe v8) (coe v12))))
                                               (coe d_bps_444 (coe v5)) (coe d_bas_446 (coe v5)))
                                            (coe
                                               MAlonzo.Code.Data.List.Base.du_map_22
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_renI_348
                                                  (coe
                                                     du_ren_670 (coe d_prm_442 (coe v5)) (coe v1)
                                                     (coe v8)))
                                               (coe d_body_448 (coe v5))))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_156
                                            (coe
                                               addInt
                                               (coe MAlonzo.Code.Data.List.Base.du_length_268 v10)
                                               (coe v9))
                                            (coe
                                               MAlonzo.Code.Data.List.Base.du_map_22
                                               (coe
                                                  du_ren_670 (coe d_prm_442 (coe v5)) (coe v1)
                                                  (coe v8))
                                               (coe d_res_450 (coe v5))))))
                                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
                    (coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe d_zb_440 (coe v5))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164 (coe v7)
                          (coe
                             addInt
                             (coe
                                addInt (coe (2 :: Integer))
                                (coe MAlonzo.Code.Data.List.Base.du_length_268 v10))
                             (coe v9))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                          (coe
                             addInt
                             (coe
                                addInt (coe (1 :: Integer))
                                (coe MAlonzo.Code.Data.List.Base.du_length_268 v10))
                             (coe v9))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164 (coe v7)
                          (coe
                             addInt
                             (coe
                                addInt (coe (1 :: Integer))
                                (coe MAlonzo.Code.Data.List.Base.du_length_268 v10))
                             (coe v9))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                          (coe
                             addInt
                             (coe
                                addInt (coe (2 :: Integer))
                                (coe MAlonzo.Code.Data.List.Base.du_length_268 v10))
                             (coe v9))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v0)
                   (coe v1) (coe v2))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.site
d_site_768 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe T_Peel_420 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_site_768 ~v0 v1 v2 v3 v4 v5 = du_site_768 v1 v2 v3 v4 v5
du_site_768 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe T_Peel_420 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_site_768 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          eqInt
                          (coe
                             MAlonzo.Code.Data.List.Base.du_length_268 (d_prm_442 (coe v5)))
                          (coe MAlonzo.Code.Data.List.Base.du_length_268 v1))
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe
                             eqInt
                             (coe
                                MAlonzo.Code.Data.List.Base.du_length_268 (d_res_450 (coe v5)))
                             (coe MAlonzo.Code.Data.List.Base.du_length_268 v2))
                          (coe
                             eqInt
                             (coe
                                MAlonzo.Code.Data.List.Base.du_length_268 (d_bps_444 (coe v5)))
                             (coe
                                MAlonzo.Code.Data.List.Base.du_length_268 (d_bas_446 (coe v5))))))
                    (coe
                       du_siteA_718 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7) (coe v5)
                       (coe du_nth_356 (coe v1) (coe d_ix_438 (coe v5))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v0)
                             (coe v1) (coe v2))
                          (coe v7)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_keep_706 (coe v0) (coe v1) (coe v2) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.consC
d_consC_790 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consC_790 ~v0 v1 v2 = du_consC_790 v1 v2
du_consC_790 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consC_790 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152 (coe v0)
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.pc
d_pc_798 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188] ->
  T_St_690 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pc_798 ~v0 v1 v2 v3 = du_pc_798 v1 v2 v3
du_pc_798 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188] ->
  T_St_690 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_pc_798 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152 v3 v4
        -> let v5
                 = coe
                     du_consC_790 (coe v3) (coe du_pc_798 (coe v0) (coe v1) (coe v4)) in
           coe
             (case coe v3 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v6 v7 v8
                  -> coe
                       du_site_768 (coe v6) (coe v7) (coe v8)
                       (coe du_pc_798 (coe v0) (coe v1) (coe v4))
                       (coe du_peelOf_632 (coe v6) (coe du_findF_640 (coe v0) (coe v6)))
                _ -> coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_156 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164 v3 v4 v5 v6 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_166 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_168
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.consB
d_consB_852 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consB_852 ~v0 v1 v2 = du_consB_852 v1 v2
du_consB_852 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consB_852 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.pbs
d_pbs_860 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188] ->
  T_St_690 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pbs_860 v0 v1 v2 v3
  = case coe v3 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      (:) v4 v5
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_184 v6 v7
               -> coe
                    d_pbsK_862 (coe v0) (coe v1) (coe v6)
                    (coe du_pc_798 (coe v1) (coe v2) (coe v7)) (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.pbsK
d_pbsK_862 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pbsK_862 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
        -> coe
             du_consB_852
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_184 (coe v2)
                (coe v6))
             (coe d_pbs_860 (coe v0) (coe v1) (coe v5) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.finF
d_finF_888 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
d_finF_888 ~v0 v1 v2 v3 = du_finF_888 v1 v2 v3
du_finF_888 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
du_finF_888 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_216
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_204 (coe v0))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_206 (coe v0))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_208 (coe v0))
             (coe v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v4)
                (coe d_ex_702 (coe v3)))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_214 (coe v0))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.entF
d_entF_898 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
d_entF_898 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
        -> coe
             du_finF_888 (coe v2) (coe v5)
             (coe
                d_pbs_860 (coe v0) (coe v1) (coe v4)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.peelF
d_peelF_908 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
d_peelF_908 v0 v1 v2
  = coe
      d_entF_898 (coe v0) (coe v1) (coe v2)
      (coe
         du_pc_798 (coe v1)
         (coe
            C_st_704
            (coe addInt (coe (1 :: Integer)) (coe du_mxF_334 (coe v2)))
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v2)))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_210 (coe v2)))
