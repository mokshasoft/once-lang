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
d_body_212 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134
d_body_212 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_168 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VBlock.params
d_params_214 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 -> [AgdaAny]
d_params_214 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_166 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.blocks
d_blocks_230 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158]
d_blocks_230 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.entry
d_entry_232 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134
d_entry_232 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_196 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.frame
d_frame_234 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 -> Integer
d_frame_234 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_192 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.name
d_name_236 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_236 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_190 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.params
d_params_238 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 -> [AgdaAny]
d_params_238 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_194 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.retw
d_retw_240 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 -> Integer
d_retw_240 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_200 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall.mxL
d_mxL_290 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer
d_mxL_290 ~v0 = du_mxL_290
du_mxL_290 :: [Integer] -> Integer
du_mxL_290
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe MAlonzo.Code.Data.Nat.Base.d__'8852'__208)
      (coe (0 :: Integer))
-- Once.LinCore.VCode.Compile.PeelCall.mxC
d_mxC_292 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 -> Integer
d_mxC_292 ~v0 v1 = du_mxC_292 v1
du_mxC_292 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 -> Integer
du_mxC_292 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 v1 v2
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8852'__208
             (coe
                du_mxL_290
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_298
                   (coe v1)))
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe
                   du_mxL_290
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_300
                      (coe v1)))
                (coe du_mxC_292 (coe v2)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_142 v1 v2
        -> coe du_mxL_290 v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_150 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe v1)
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe du_mxL_290 v3)
                (coe du_mxL_290 v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_152 v1
        -> coe du_mxL_290 v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_154
        -> coe (0 :: Integer)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.mxF
d_mxF_314 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 -> Integer
d_mxF_314 ~v0 v1 = du_mxF_314 v1
du_mxF_314 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 -> Integer
du_mxF_314 v0
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
      (coe
         du_mxL_290
         (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_194 (coe v0)))
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8852'__208
         (coe
            du_mxC_292
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_196 (coe v0)))
         (coe
            MAlonzo.Code.Data.List.Base.du_foldr_216
            (coe
               (\ v1 v2 ->
                  MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                    (coe
                       du_mxL_290
                       (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_166 (coe v1)))
                    (coe
                       MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                       (coe
                          du_mxC_292
                          (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_168 (coe v1)))
                       (coe v2))))
            (coe (0 :: Integer))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v0))))
-- Once.LinCore.VCode.Compile.PeelCall.sucM
d_sucM_322 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe Integer -> Maybe Integer
d_sucM_322 ~v0 v1 = du_sucM_322 v1
du_sucM_322 :: Maybe Integer -> Maybe Integer
du_sucM_322 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe addInt (coe (1 :: Integer)) (coe v1))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.idx
d_idx_326 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Maybe Integer
d_idx_326 ~v0 v1 v2 = du_idx_326 v1 v2
du_idx_326 :: [Integer] -> Integer -> Maybe Integer
du_idx_326 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v2) (coe v1))
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe (0 :: Integer)))
             (coe du_sucM_322 (coe du_idx_326 (coe v3) (coe v1)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.nth
d_nth_336 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Maybe Integer
d_nth_336 ~v0 v1 v2 = du_nth_336 v1 v2
du_nth_336 :: [Integer] -> Integer -> Maybe Integer
du_nth_336 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_nth_336 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.pureL
d_pureL_350 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_pureL_350 ~v0 v1 = du_pureL_350 v1
du_pureL_350 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_pureL_350 v0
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
d_consI_374 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consI_374 ~v0 v1 v2 = du_consI_374 v1 v2
du_consI_374 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consI_374 v0 v1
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
d_leafB_384 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_leafB_384 ~v0 v1 v2 = du_leafB_384 v1 v2
du_leafB_384 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_leafB_384 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 v3 v4
           -> case coe v1 of
                _ | coe geqInt (coe v1) (coe (1 :: Integer)) ->
                    let v5 = subInt (coe v1) (coe (1 :: Integer)) in
                    coe
                      (coe
                         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                         (coe du_pureL_350 (coe v3))
                         (coe du_consI_374 (coe v3) (coe du_leafB_384 (coe v4) (coe v5)))
                         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
                _ -> coe v2
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_152 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v3))
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.PeelCall.Peel
d_Peel_400 a0 = ()
data T_Peel_400
  = C_pl_434 Integer Bool [Integer] [Integer] [Integer]
             [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] [Integer]
             Integer
-- Once.LinCore.VCode.Compile.PeelCall.Peel.ix
d_ix_418 :: T_Peel_400 -> Integer
d_ix_418 v0
  = case coe v0 of
      C_pl_434 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.zb
d_zb_420 :: T_Peel_400 -> Bool
d_zb_420 v0
  = case coe v0 of
      C_pl_434 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.prm
d_prm_422 :: T_Peel_400 -> [Integer]
d_prm_422 v0
  = case coe v0 of
      C_pl_434 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.bps
d_bps_424 :: T_Peel_400 -> [Integer]
d_bps_424 v0
  = case coe v0 of
      C_pl_434 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.bas
d_bas_426 :: T_Peel_400 -> [Integer]
d_bas_426 v0
  = case coe v0 of
      C_pl_434 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.body
d_body_428 ::
  T_Peel_400 -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_body_428 v0
  = case coe v0 of
      C_pl_434 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.res
d_res_430 :: T_Peel_400 -> [Integer]
d_res_430 v0
  = case coe v0 of
      C_pl_434 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.mx
d_mx_432 :: T_Peel_400 -> Integer
d_mx_432 v0
  = case coe v0 of
      C_pl_434 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.mkP
d_mkP_436 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Bool ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_Peel_400
d_mkP_436 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_mkP_436 v1 v2 v3 v4 v5 v6 v7
du_mkP_436 ::
  Integer ->
  Bool ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_Peel_400
du_mkP_436 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> case coe v7 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       C_pl_434 (coe v0) (coe v1) (coe v2) (coe v5) (coe v4) (coe v8)
                       (coe v9) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.sideP
d_sideP_466 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Bool ->
  [Integer] ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 ->
  Maybe T_Peel_400
d_sideP_466 ~v0 v1 v2 v3 v4 v5 v6 = du_sideP_466 v1 v2 v3 v4 v5 v6
du_sideP_466 ::
  Integer ->
  Bool ->
  [Integer] ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 ->
  Maybe T_Peel_400
du_sideP_466 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_170 v7 v8
               -> coe
                    du_mkP_436 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v7)
                    (coe du_leafB_384 (coe v8) (coe (4 :: Integer)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.orP
d_orP_492 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe T_Peel_400 -> Maybe T_Peel_400 -> Maybe T_Peel_400
d_orP_492 ~v0 v1 v2 = du_orP_492 v1 v2
du_orP_492 ::
  Maybe T_Peel_400 -> Maybe T_Peel_400 -> Maybe T_Peel_400
du_orP_492 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v0
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.ixP
d_ixP_500 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 ->
  Maybe Integer -> Maybe T_Peel_400
d_ixP_500 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_ixP_500 v1 v2 v3 v4 v5 v6 v7
du_ixP_500 ::
  [Integer] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 ->
  Maybe Integer -> Maybe T_Peel_400
du_ixP_500 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> coe
             du_orP_492
             (coe
                du_sideP_466 (coe v7)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10) (coe v0) (coe v1)
                (coe v2) (coe v4))
             (coe
                du_sideP_466 (coe v7)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v0) (coe v1)
                (coe v3) (coe v5))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.brtP
d_brtP_528 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  Maybe T_Peel_400
d_brtP_528 ~v0 v1 v2 v3 v4 = du_brtP_528 v1 v2 v3 v4
du_brtP_528 ::
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  Maybe T_Peel_400
du_brtP_528 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_150 v5 v6 v7 v8 v9
           -> coe
                du_ixP_500 (coe v0) (coe v2) (coe v7) (coe v9)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_blockAt_580
                   (coe v1) (coe v6))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_blockAt_580
                   (coe v1) (coe v8))
                (coe du_idx_326 (coe v0) (coe v5))
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.PeelCall.selfC
d_selfC_554 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 -> Integer
d_selfC_554 ~v0 v1 v2 = du_selfC_554 v1 v2
du_selfC_554 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 -> Integer
du_selfC_554 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 v2 v3
        -> let v4 = coe du_selfC_554 (coe v0) (coe v3) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v5 v6 v7
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions.du_eqName_208
                          (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v0))
                          (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v5)))
                       (coe
                          addInt (coe (1 :: Integer)) (coe du_selfC_554 (coe v0) (coe v3)))
                       (coe du_selfC_554 (coe v0) (coe v3))
                _ -> coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_142 v2 v3
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_150 v2 v3 v4 v5 v6
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_152 v2
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_154
        -> coe (0 :: Integer)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.selfF
d_selfF_596 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 -> Integer
d_selfF_596 ~v0 v1 v2 = du_selfF_596 v1 v2
du_selfF_596 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 -> Integer
du_selfF_596 v0 v1
  = coe
      addInt
      (coe
         du_selfC_554 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_196 (coe v1)))
      (coe
         MAlonzo.Code.Data.List.Base.du_foldr_216
         (coe
            (\ v2 ->
               addInt
                 (coe
                    du_selfC_554 (coe v0)
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_168 (coe v2)))))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v1)))
-- Once.LinCore.VCode.Compile.PeelCall.twice
d_twice_606 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Integer -> Bool
d_twice_606 ~v0 v1 = du_twice_606 v1
du_twice_606 :: Integer -> Bool
du_twice_606 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         _ | coe geqInt (coe v0) (coe (2 :: Integer)) ->
             coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         1 -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.PeelCall.peelOf
d_peelOf_612 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  Maybe T_Peel_400
d_peelOf_612 ~v0 v1 v2 = du_peelOf_612 v1 v2
du_peelOf_612 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  Maybe T_Peel_400
du_peelOf_612 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_twice_606 (coe du_selfF_596 (coe v0) (coe v2)))
             (coe
                du_brtP_528
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_194 (coe v2))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v2))
                (coe du_mxF_314 (coe v2))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_196 (coe v2)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.findF
d_findF_620 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
d_findF_620 ~v0 v1 v2 = du_findF_620 v1 v2
du_findF_620 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
du_findF_620 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions.du_eqName_208
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_190 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v1)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2))
             (coe du_findF_620 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.renM
d_renM_630 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Integer -> Maybe Integer -> Integer
d_renM_630 ~v0 v1 v2 v3 = du_renM_630 v1 v2 v3
du_renM_630 :: Integer -> Integer -> Maybe Integer -> Integer
du_renM_630 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3 -> coe v3
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe addInt (coe v0) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.argAt
d_argAt_642 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Maybe Integer -> Maybe Integer
d_argAt_642 ~v0 v1 v2 = du_argAt_642 v1 v2
du_argAt_642 :: [Integer] -> Maybe Integer -> Maybe Integer
du_argAt_642 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe du_nth_336 (coe v0) (coe v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.ren
d_ren_650 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Integer -> Integer -> Integer
d_ren_650 ~v0 v1 v2 v3 v4 = du_ren_650 v1 v2 v3 v4
du_ren_650 ::
  [Integer] -> [Integer] -> Integer -> Integer -> Integer
du_ren_650 v0 v1 v2 v3
  = coe
      du_renM_630 (coe v2) (coe v3)
      (coe du_argAt_642 (coe v1) (coe du_idx_326 (coe v0) (coe v3)))
-- Once.LinCore.VCode.Compile.PeelCall.pre
d_pre_660 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134
d_pre_660 ~v0 v1 v2 = du_pre_660 v1 v2
du_pre_660 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134
du_pre_660 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 (coe v2)
             (coe du_pre_660 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.St
d_St_670 a0 = ()
data T_St_670
  = C_st_684 Integer Integer
             [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158]
-- Once.LinCore.VCode.Compile.PeelCall.St.nx
d_nx_678 :: T_St_670 -> Integer
d_nx_678 v0
  = case coe v0 of
      C_st_684 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.St.n0
d_n0_680 :: T_St_670 -> Integer
d_n0_680 v0
  = case coe v0 of
      C_st_684 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.St.ex
d_ex_682 ::
  T_St_670 -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158]
d_ex_682 v0
  = case coe v0 of
      C_st_684 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.keep
d_keep_686 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_keep_686 ~v0 v1 v2 v3 v4 = du_keep_686 v1 v2 v3 v4
du_keep_686 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_keep_686 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v0)
                   (coe v1) (coe v2))
                (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.siteA
d_siteA_698 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  T_St_670 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  T_Peel_400 ->
  Maybe Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_siteA_698 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_siteA_698 v1 v2 v3 v4 v5 v6 v7
du_siteA_698 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  T_St_670 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  T_Peel_400 ->
  Maybe Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_siteA_698 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> case coe v3 of
             C_st_684 v8 v9 v10
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       C_st_684
                       (coe
                          addInt (coe addInt (coe (1 :: Integer)) (coe d_mx_432 (coe v5)))
                          (coe v8))
                       (coe v9)
                       (coe
                          MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v10)
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_170 (coe v2)
                                (coe v4))
                             (coe
                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_170
                                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v0)
                                         (coe v1) (coe v2))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_142
                                         (coe
                                            addInt
                                            (coe MAlonzo.Code.Data.List.Base.du_length_268 v10)
                                            (coe v9))
                                         (coe v2))))
                                (coe
                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_170
                                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                      (coe
                                         du_pre_660
                                         (coe
                                            MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                            (coe
                                               MAlonzo.Code.Data.List.Base.du_zipWith_104
                                               (coe
                                                  (\ v11 v12 ->
                                                     coe
                                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                                                       (coe
                                                          du_ren_650 (coe d_prm_422 (coe v5))
                                                          (coe v1) (coe v8) (coe v11))
                                                       (coe
                                                          du_ren_650 (coe d_prm_422 (coe v5))
                                                          (coe v1) (coe v8) (coe v12))))
                                               (coe d_bps_424 (coe v5)) (coe d_bas_426 (coe v5)))
                                            (coe
                                               MAlonzo.Code.Data.List.Base.du_map_22
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_renI_328
                                                  (coe
                                                     du_ren_650 (coe d_prm_422 (coe v5)) (coe v1)
                                                     (coe v8)))
                                               (coe d_body_428 (coe v5))))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_142
                                            (coe
                                               addInt
                                               (coe MAlonzo.Code.Data.List.Base.du_length_268 v10)
                                               (coe v9))
                                            (coe
                                               MAlonzo.Code.Data.List.Base.du_map_22
                                               (coe
                                                  du_ren_650 (coe d_prm_422 (coe v5)) (coe v1)
                                                  (coe v8))
                                               (coe d_res_430 (coe v5))))))
                                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
                    (coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe d_zb_420 (coe v5))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_150 (coe v7)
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
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_150 (coe v7)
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
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v0)
                   (coe v1) (coe v2))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.site
d_site_748 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe T_Peel_400 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_site_748 ~v0 v1 v2 v3 v4 v5 = du_site_748 v1 v2 v3 v4 v5
du_site_748 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe T_Peel_400 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_site_748 v0 v1 v2 v3 v4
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
                             MAlonzo.Code.Data.List.Base.du_length_268 (d_prm_422 (coe v5)))
                          (coe MAlonzo.Code.Data.List.Base.du_length_268 v1))
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe
                             eqInt
                             (coe
                                MAlonzo.Code.Data.List.Base.du_length_268 (d_res_430 (coe v5)))
                             (coe MAlonzo.Code.Data.List.Base.du_length_268 v2))
                          (coe
                             eqInt
                             (coe
                                MAlonzo.Code.Data.List.Base.du_length_268 (d_bps_424 (coe v5)))
                             (coe
                                MAlonzo.Code.Data.List.Base.du_length_268 (d_bas_426 (coe v5))))))
                    (coe
                       du_siteA_698 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7) (coe v5)
                       (coe du_nth_336 (coe v1) (coe d_ix_418 (coe v5))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v0)
                             (coe v1) (coe v2))
                          (coe v7)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_keep_686 (coe v0) (coe v1) (coe v2) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.consC
d_consC_770 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consC_770 ~v0 v1 v2 = du_consC_770 v1 v2
du_consC_770 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consC_770 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 (coe v0)
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.pc
d_pc_778 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174] ->
  T_St_670 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pc_778 ~v0 v1 v2 v3 = du_pc_778 v1 v2 v3
du_pc_778 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174] ->
  T_St_670 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_pc_778 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 v3 v4
        -> let v5
                 = coe
                     du_consC_770 (coe v3) (coe du_pc_778 (coe v0) (coe v1) (coe v4)) in
           coe
             (case coe v3 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v6 v7 v8
                  -> coe
                       du_site_748 (coe v6) (coe v7) (coe v8)
                       (coe du_pc_778 (coe v0) (coe v1) (coe v4))
                       (coe du_peelOf_612 (coe v6) (coe du_findF_620 (coe v0) (coe v6)))
                _ -> coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_142 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_150 v3 v4 v5 v6 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_152 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_154
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.consB
d_consB_832 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consB_832 ~v0 v1 v2 = du_consB_832 v1 v2
du_consB_832 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consB_832 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.pbs
d_pbs_840 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174] ->
  T_St_670 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pbs_840 v0 v1 v2 v3
  = case coe v3 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      (:) v4 v5
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_170 v6 v7
               -> coe
                    d_pbsK_842 (coe v0) (coe v1) (coe v6)
                    (coe du_pc_778 (coe v1) (coe v2) (coe v7)) (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.pbsK
d_pbsK_842 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pbsK_842 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
        -> coe
             du_consB_832
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_170 (coe v2)
                (coe v6))
             (coe d_pbs_840 (coe v0) (coe v1) (coe v5) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.finF
d_finF_868 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
d_finF_868 ~v0 v1 v2 v3 = du_finF_868 v1 v2 v3
du_finF_868 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
du_finF_868 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_202
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_190 (coe v0))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_192 (coe v0))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_194 (coe v0))
             (coe v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v4)
                (coe d_ex_682 (coe v3)))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_200 (coe v0))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.entF
d_entF_878 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
d_entF_878 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
        -> coe
             du_finF_868 (coe v2) (coe v5)
             (coe
                d_pbs_840 (coe v0) (coe v1) (coe v4)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.peelF
d_peelF_888 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
d_peelF_888 v0 v1 v2
  = coe
      d_entF_878 (coe v0) (coe v1) (coe v2)
      (coe
         du_pc_778 (coe v1)
         (coe
            C_st_684
            (coe addInt (coe (1 :: Integer)) (coe du_mxF_314 (coe v2)))
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v2)))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_196 (coe v2)))
