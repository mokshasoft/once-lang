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
d_body_242 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_body_242 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VBlock.params
d_params_244 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> [AgdaAny]
d_params_244 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.blocks
d_blocks_260 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_260 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.entry
d_entry_262 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_262 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.frame
d_frame_264 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_264 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.name
d_name_266 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_266 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.params
d_params_268 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_268 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.retw
d_retw_270 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_270 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall.mxL
d_mxL_342 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer
d_mxL_342 ~v0 = du_mxL_342
du_mxL_342 :: [Integer] -> Integer
du_mxL_342
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe MAlonzo.Code.Data.Nat.Base.d__'8852'__208)
      (coe (0 :: Integer))
-- Once.LinCore.VCode.Compile.PeelCall.mxC
d_mxC_344 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
d_mxC_344 ~v0 v1 = du_mxC_344 v1
du_mxC_344 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
du_mxC_344 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8852'__208
             (coe
                du_mxL_342
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_350
                   (coe v1)))
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe
                   du_mxL_342
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_352
                      (coe v1)))
                (coe du_mxC_344 (coe v2)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2
        -> coe du_mxL_342 v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe v1)
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe du_mxL_342 v3)
                (coe du_mxL_342 v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1
        -> coe du_mxL_342 v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe (0 :: Integer)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.mxF
d_mxF_366 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_mxF_366 ~v0 v1 = du_mxF_366 v1
du_mxF_366 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_mxF_366 v0
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
      (coe
         du_mxL_342
         (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)))
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8852'__208
         (coe
            du_mxC_344
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)))
         (coe
            MAlonzo.Code.Data.List.Base.du_foldr_216
            (coe
               (\ v1 v2 ->
                  MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                    (coe
                       du_mxL_342
                       (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v1)))
                    (coe
                       MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                       (coe
                          du_mxC_344
                          (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1)))
                       (coe v2))))
            (coe (0 :: Integer))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0))))
-- Once.LinCore.VCode.Compile.PeelCall.sucM
d_sucM_374 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe Integer -> Maybe Integer
d_sucM_374 ~v0 v1 = du_sucM_374 v1
du_sucM_374 :: Maybe Integer -> Maybe Integer
du_sucM_374 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe addInt (coe (1 :: Integer)) (coe v1))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.idx
d_idx_378 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Maybe Integer
d_idx_378 ~v0 v1 v2 = du_idx_378 v1 v2
du_idx_378 :: [Integer] -> Integer -> Maybe Integer
du_idx_378 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v2) (coe v1))
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe (0 :: Integer)))
             (coe du_sucM_374 (coe du_idx_378 (coe v3) (coe v1)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.nth
d_nth_388 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Maybe Integer
d_nth_388 ~v0 v1 v2 = du_nth_388 v1 v2
du_nth_388 :: [Integer] -> Integer -> Maybe Integer
du_nth_388 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_nth_388 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.pureL
d_pureL_402 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_pureL_402 ~v0 v1 = du_pureL_402 v1
du_pureL_402 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_pureL_402 v0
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
d_consI_426 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consI_426 ~v0 v1 v2 = du_consI_426 v1 v2
du_consI_426 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consI_426 v0 v1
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
d_leafB_436 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_leafB_436 ~v0 v1 v2 = du_leafB_436 v1 v2
du_leafB_436 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_leafB_436 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
           -> case coe v1 of
                _ | coe geqInt (coe v1) (coe (1 :: Integer)) ->
                    let v5 = subInt (coe v1) (coe (1 :: Integer)) in
                    coe
                      (coe
                         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                         (coe du_pureL_402 (coe v3))
                         (coe du_consI_426 (coe v3) (coe du_leafB_436 (coe v4) (coe v5)))
                         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
                _ -> coe v2
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v3))
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.PeelCall.Peel
d_Peel_452 a0 = ()
data T_Peel_452
  = C_pl_486 Integer Bool [Integer] [Integer] [Integer]
             [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] [Integer]
             Integer
-- Once.LinCore.VCode.Compile.PeelCall.Peel.ix
d_ix_470 :: T_Peel_452 -> Integer
d_ix_470 v0
  = case coe v0 of
      C_pl_486 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.zb
d_zb_472 :: T_Peel_452 -> Bool
d_zb_472 v0
  = case coe v0 of
      C_pl_486 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.prm
d_prm_474 :: T_Peel_452 -> [Integer]
d_prm_474 v0
  = case coe v0 of
      C_pl_486 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.bps
d_bps_476 :: T_Peel_452 -> [Integer]
d_bps_476 v0
  = case coe v0 of
      C_pl_486 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.bas
d_bas_478 :: T_Peel_452 -> [Integer]
d_bas_478 v0
  = case coe v0 of
      C_pl_486 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.body
d_body_480 ::
  T_Peel_452 -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_body_480 v0
  = case coe v0 of
      C_pl_486 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.res
d_res_482 :: T_Peel_452 -> [Integer]
d_res_482 v0
  = case coe v0 of
      C_pl_486 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.mx
d_mx_484 :: T_Peel_452 -> Integer
d_mx_484 v0
  = case coe v0 of
      C_pl_486 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.mkP
d_mkP_488 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Bool ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_Peel_452
d_mkP_488 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_mkP_488 v1 v2 v3 v4 v5 v6 v7
du_mkP_488 ::
  Integer ->
  Bool ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_Peel_452
du_mkP_488 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> case coe v7 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       C_pl_486 (coe v0) (coe v1) (coe v2) (coe v5) (coe v4) (coe v8)
                       (coe v9) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.sideP
d_sideP_518 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Bool ->
  [Integer] ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  Maybe T_Peel_452
d_sideP_518 ~v0 v1 v2 v3 v4 v5 v6 = du_sideP_518 v1 v2 v3 v4 v5 v6
du_sideP_518 ::
  Integer ->
  Bool ->
  [Integer] ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  Maybe T_Peel_452
du_sideP_518 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224 v7 v8
               -> coe
                    du_mkP_488 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v7)
                    (coe du_leafB_436 (coe v8) (coe (4 :: Integer)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.orP
d_orP_544 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe T_Peel_452 -> Maybe T_Peel_452 -> Maybe T_Peel_452
d_orP_544 ~v0 v1 v2 = du_orP_544 v1 v2
du_orP_544 ::
  Maybe T_Peel_452 -> Maybe T_Peel_452 -> Maybe T_Peel_452
du_orP_544 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v0
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.ixP
d_ixP_552 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  Maybe Integer -> Maybe T_Peel_452
d_ixP_552 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_ixP_552 v1 v2 v3 v4 v5 v6 v7
du_ixP_552 ::
  [Integer] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  Maybe Integer -> Maybe T_Peel_452
du_ixP_552 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> coe
             du_orP_544
             (coe
                du_sideP_518 (coe v7)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10) (coe v0) (coe v1)
                (coe v2) (coe v4))
             (coe
                du_sideP_518 (coe v7)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v0) (coe v1)
                (coe v3) (coe v5))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.brtP
d_brtP_580 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe T_Peel_452
d_brtP_580 ~v0 v1 v2 v3 v4 = du_brtP_580 v1 v2 v3 v4
du_brtP_580 ::
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe T_Peel_452
du_brtP_580 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v5 v6 v7 v8 v9
           -> coe
                du_ixP_552 (coe v0) (coe v2) (coe v7) (coe v9)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_blockAt_732
                   (coe v1) (coe v6))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_blockAt_732
                   (coe v1) (coe v8))
                (coe du_idx_378 (coe v0) (coe v5))
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.PeelCall.selfC
d_selfC_606 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
d_selfC_606 ~v0 v1 v2 = du_selfC_606 v1 v2
du_selfC_606 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
du_selfC_606 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> let v4 = coe du_selfC_606 (coe v0) (coe v3) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v5 v6 v7
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions.du_eqName_236
                          (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v0))
                          (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v5)))
                       (coe
                          addInt (coe (1 :: Integer)) (coe du_selfC_606 (coe v0) (coe v3)))
                       (coe du_selfC_606 (coe v0) (coe v3))
                _ -> coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe (0 :: Integer)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.selfF
d_selfF_648 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_selfF_648 ~v0 v1 v2 = du_selfF_648 v1 v2
du_selfF_648 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_selfF_648 v0 v1
  = coe
      addInt
      (coe
         du_selfC_606 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v1)))
      (coe
         MAlonzo.Code.Data.List.Base.du_foldr_216
         (coe
            (\ v2 ->
               addInt
                 (coe
                    du_selfC_606 (coe v0)
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1)))
-- Once.LinCore.VCode.Compile.PeelCall.twice
d_twice_658 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Integer -> Bool
d_twice_658 ~v0 v1 = du_twice_658 v1
du_twice_658 :: Integer -> Bool
du_twice_658 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         _ | coe geqInt (coe v0) (coe (2 :: Integer)) ->
             coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         1 -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.PeelCall.peelOf
d_peelOf_664 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Maybe T_Peel_452
d_peelOf_664 ~v0 v1 v2 = du_peelOf_664 v1 v2
du_peelOf_664 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Maybe T_Peel_452
du_peelOf_664 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_twice_658 (coe du_selfF_648 (coe v0) (coe v2)))
             (coe
                du_brtP_580
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v2))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v2))
                (coe du_mxF_366 (coe v2))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v2)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.findF
d_findF_672 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_findF_672 ~v0 v1 v2 = du_findF_672 v1 v2
du_findF_672 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_findF_672 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions.du_eqName_236
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v1)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2))
             (coe du_findF_672 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.renM
d_renM_682 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Integer -> Maybe Integer -> Integer
d_renM_682 ~v0 v1 v2 v3 = du_renM_682 v1 v2 v3
du_renM_682 :: Integer -> Integer -> Maybe Integer -> Integer
du_renM_682 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3 -> coe v3
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe addInt (coe v0) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.argAt
d_argAt_694 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Maybe Integer -> Maybe Integer
d_argAt_694 ~v0 v1 v2 = du_argAt_694 v1 v2
du_argAt_694 :: [Integer] -> Maybe Integer -> Maybe Integer
du_argAt_694 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe du_nth_388 (coe v0) (coe v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.ren
d_ren_702 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Integer -> Integer -> Integer
d_ren_702 ~v0 v1 v2 v3 v4 = du_ren_702 v1 v2 v3 v4
du_ren_702 ::
  [Integer] -> [Integer] -> Integer -> Integer -> Integer
du_ren_702 v0 v1 v2 v3
  = coe
      du_renM_682 (coe v2) (coe v3)
      (coe du_argAt_694 (coe v1) (coe du_idx_378 (coe v0) (coe v3)))
-- Once.LinCore.VCode.Compile.PeelCall.pre
d_pre_712 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_pre_712 ~v0 v1 v2 = du_pre_712 v1 v2
du_pre_712 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_pre_712 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
             (coe du_pre_712 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.St
d_St_722 a0 = ()
data T_St_722
  = C_st_736 Integer Integer
             [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
-- Once.LinCore.VCode.Compile.PeelCall.St.nx
d_nx_730 :: T_St_722 -> Integer
d_nx_730 v0
  = case coe v0 of
      C_st_736 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.St.n0
d_n0_732 :: T_St_722 -> Integer
d_n0_732 v0
  = case coe v0 of
      C_st_736 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.St.ex
d_ex_734 ::
  T_St_722 -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_ex_734 v0
  = case coe v0 of
      C_st_736 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.keep
d_keep_738 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_keep_738 ~v0 v1 v2 v3 v4 = du_keep_738 v1 v2 v3 v4
du_keep_738 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_keep_738 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v0)
                   (coe v1) (coe v2))
                (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.siteA
d_siteA_750 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  T_St_722 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_Peel_452 ->
  Maybe Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_siteA_750 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_siteA_750 v1 v2 v3 v4 v5 v6 v7
du_siteA_750 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  T_St_722 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_Peel_452 ->
  Maybe Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_siteA_750 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> case coe v3 of
             C_st_736 v8 v9 v10
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       C_st_736
                       (coe
                          addInt (coe addInt (coe (1 :: Integer)) (coe d_mx_484 (coe v5)))
                          (coe v8))
                       (coe v9)
                       (coe
                          MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v10)
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224 (coe v2)
                                (coe v4))
                             (coe
                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v0)
                                         (coe v1) (coe v2))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196
                                         (coe
                                            addInt
                                            (coe MAlonzo.Code.Data.List.Base.du_length_268 v10)
                                            (coe v9))
                                         (coe v2))))
                                (coe
                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                      (coe
                                         du_pre_712
                                         (coe
                                            MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                            (coe
                                               MAlonzo.Code.Data.List.Base.du_zipWith_104
                                               (coe
                                                  (\ v11 v12 ->
                                                     coe
                                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                                                       (coe
                                                          du_ren_702 (coe d_prm_474 (coe v5))
                                                          (coe v1) (coe v8) (coe v11))
                                                       (coe
                                                          du_ren_702 (coe d_prm_474 (coe v5))
                                                          (coe v1) (coe v8) (coe v12))))
                                               (coe d_bps_476 (coe v5)) (coe d_bas_478 (coe v5)))
                                            (coe
                                               MAlonzo.Code.Data.List.Base.du_map_22
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_renI_382
                                                  (coe
                                                     du_ren_702 (coe d_prm_474 (coe v5)) (coe v1)
                                                     (coe v8)))
                                               (coe d_body_480 (coe v5))))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196
                                            (coe
                                               addInt
                                               (coe MAlonzo.Code.Data.List.Base.du_length_268 v10)
                                               (coe v9))
                                            (coe
                                               MAlonzo.Code.Data.List.Base.du_map_22
                                               (coe
                                                  du_ren_702 (coe d_prm_474 (coe v5)) (coe v1)
                                                  (coe v8))
                                               (coe d_res_482 (coe v5))))))
                                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
                    (coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe d_zb_472 (coe v5))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v7)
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
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v7)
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
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v0)
                   (coe v1) (coe v2))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.site
d_site_800 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe T_Peel_452 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_site_800 ~v0 v1 v2 v3 v4 v5 = du_site_800 v1 v2 v3 v4 v5
du_site_800 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe T_Peel_452 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_site_800 v0 v1 v2 v3 v4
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
                             MAlonzo.Code.Data.List.Base.du_length_268 (d_prm_474 (coe v5)))
                          (coe MAlonzo.Code.Data.List.Base.du_length_268 v1))
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe
                             eqInt
                             (coe
                                MAlonzo.Code.Data.List.Base.du_length_268 (d_res_482 (coe v5)))
                             (coe MAlonzo.Code.Data.List.Base.du_length_268 v2))
                          (coe
                             eqInt
                             (coe
                                MAlonzo.Code.Data.List.Base.du_length_268 (d_bps_476 (coe v5)))
                             (coe
                                MAlonzo.Code.Data.List.Base.du_length_268 (d_bas_478 (coe v5))))))
                    (coe
                       du_siteA_750 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7) (coe v5)
                       (coe du_nth_388 (coe v1) (coe d_ix_470 (coe v5))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v0)
                             (coe v1) (coe v2))
                          (coe v7)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_keep_738 (coe v0) (coe v1) (coe v2) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.consC
d_consC_822 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consC_822 ~v0 v1 v2 = du_consC_822 v1 v2
du_consC_822 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consC_822 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v0)
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.pc
d_pc_830 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  T_St_722 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pc_830 ~v0 v1 v2 v3 = du_pc_830 v1 v2 v3
du_pc_830 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  T_St_722 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_pc_830 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
        -> let v5
                 = coe
                     du_consC_822 (coe v3) (coe du_pc_830 (coe v0) (coe v1) (coe v4)) in
           coe
             (case coe v3 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v6 v7 v8
                  -> coe
                       du_site_800 (coe v6) (coe v7) (coe v8)
                       (coe du_pc_830 (coe v0) (coe v1) (coe v4))
                       (coe du_peelOf_664 (coe v6) (coe du_findF_672 (coe v0) (coe v6)))
                _ -> coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v3 v4 v5 v6 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.consB
d_consB_884 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consB_884 ~v0 v1 v2 = du_consB_884 v1 v2
du_consB_884 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consB_884 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.pbs
d_pbs_892 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  T_St_722 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pbs_892 v0 v1 v2 v3
  = case coe v3 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      (:) v4 v5
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224 v6 v7
               -> coe
                    d_pbsK_894 (coe v0) (coe v1) (coe v6)
                    (coe du_pc_830 (coe v1) (coe v2) (coe v7)) (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.pbsK
d_pbsK_894 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pbsK_894 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
        -> coe
             du_consB_884
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224 (coe v2)
                (coe v6))
             (coe d_pbs_892 (coe v0) (coe v1) (coe v5) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.finF
d_finF_920 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_finF_920 ~v0 v1 v2 v3 = du_finF_920 v1 v2 v3
du_finF_920 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_finF_920 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_256
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0))
             (coe v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v4)
                (coe d_ex_734 (coe v3)))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.entF
d_entF_930 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_entF_930 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
        -> coe
             du_finF_920 (coe v2) (coe v5)
             (coe
                d_pbs_892 (coe v0) (coe v1) (coe v4)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.peelF
d_peelF_940 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_peelF_940 v0 v1 v2
  = coe
      d_entF_930 (coe v0) (coe v1) (coe v2)
      (coe
         du_pc_830 (coe v1)
         (coe
            C_st_736
            (coe addInt (coe (1 :: Integer)) (coe du_mxF_366 (coe v2)))
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v2)))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v2)))
