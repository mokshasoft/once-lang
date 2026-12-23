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

module MAlonzo.Code.Once.LinCore.VCode.Passes.OpsKept where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Properties
import qualified MAlonzo.Code.Data.Empty
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Compile.Loader
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Cover
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.CoverB
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Ops
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Ops
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Walk.CoverFacts
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Walk.Ops
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Image.ProgramOps
import qualified MAlonzo.Code.Once.LinCore.VCode.Sim.Base.WhichCall
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core
import qualified MAlonzo.Code.Relation.Nullary.Reflects

-- Once.LinCore.VCode.Passes.OpsKept._.V
d_V_22 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110
d_V_22 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444
      (coe
         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
      (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)
-- Once.LinCore.VCode.Passes.OpsKept._.W.ncty
d_ncty_48 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_ncty_48 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956
      (coe
         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
      (coe v2) (coe v3) (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3))
-- Once.LinCore.VCode.Passes.OpsKept._.PO.AccOps
d_AccOps_64 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> ()
d_AccOps_64 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.PO.ArmOps
d_ArmOps_66 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> ()
d_ArmOps_66 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.I.BAIn
d_BAIn_156 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> ()
d_BAIn_156 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.one
d_one_316 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Base.WhichCall.T_ArmKey_568 ->
  Integer -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_one_316 v0 v1 v2 v3 v4 v5 v6 v7 ~v8
  = du_one_316 v0 v1 v2 v3 v4 v5 v6 v7
du_one_316 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_one_316 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v8
        -> coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v8
        -> coe
             (\ v9 v10 ->
                coe
                  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Ops.du_rec'45'arm_6182
                  (coe
                     MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                  (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v0)
                  (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3))
                  (coe
                     MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956
                     (coe
                        MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                     (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
                     (coe v2) (coe v3) (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)))
                  (\ v11 ->
                     coe
                       MAlonzo.Code.Once.LinCore.Image.Universe.du_blocks'45'in_6996
                       (coe
                          MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                       (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
                       (coe v2) (coe v3) (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)))
                  (coe v4) (coe v5)
                  (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v7))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Image.ProgramOps.du_low'45'ops_2224
                     (coe
                        MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                     (coe MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'ffi_230 (coe v0))
                     (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v0)
                     (coe v1) (coe v2) (coe v3)
                     (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)) (coe v4) (coe v5))
                  (coe v9) (coe v10))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.OpsKept._.go
d_go_342 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_go_342 v0 v1 v2 v3 v4 v5 v6
  = case coe v4 of
      []
        -> coe
             seq (coe v5)
             (coe
                seq (coe v6)
                (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50))
      (:) v7 v8
        -> case coe v7 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
               -> case coe v5 of
                    MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v13 v14
                      -> case coe v6 of
                           MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v17 v18
                             -> coe
                                  MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                                  (\ v19 ->
                                     coe
                                       du_one_316 (coe v0) (coe v1) (coe v2) (coe v3) (coe v9)
                                       (coe v10) (coe v13) (coe v17))
                                  (d_go_342
                                     (coe v0) (coe v1) (coe v2) (coe v3) (coe v8) (coe v14)
                                     (coe v18))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.OpsKept._.arm-ops
d_arm'45'ops_358 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_arm'45'ops_358 v0 v1 v2 v3 v4
  = coe
      d_go_342 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432
         (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)))
      (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_algs'45'all_6960
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
         (coe v2) (coe v3) (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)))
-- Once.LinCore.VCode.Passes.OpsKept._.CovK
d_CovK_364 a0 a1 a2 a3 a4 a5 = ()
data T_CovK_364
  = C_covk_380 MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Cover.T_CovM_2184 |
    C_covkB_398 MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.CoverB.T_CovMB_1938
-- Once.LinCore.VCode.Passes.OpsKept._.covK?
d_covK'63'_404 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  Maybe T_CovK_364
d_covK'63'_404 v0 v1 v2 v3 v4 v5
  = let v6 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092 v7 v8 v9 v13
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v14 v15 v16
                  -> case coe v14 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v17
                         -> case coe v15 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v18
                                -> case coe v18 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v19 v20
                                       -> case coe v19 of
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                                              -> case coe v20 of
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v21 v22
                                                     -> case coe v21 of
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v23
                                                            -> case coe v22 of
                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
                                                                   -> case coe v16 of
                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v24
                                                                          -> case coe v24 of
                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v25 v26
                                                                                 -> case coe v25 of
                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                                                                                        -> case coe
                                                                                                  v26 of
                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v27 v28
                                                                                               -> case coe
                                                                                                         v27 of
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v29
                                                                                                      -> case coe
                                                                                                                v28 of
                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
                                                                                                             -> coe
                                                                                                                  MAlonzo.Code.Data.Maybe.Base.du_map_64
                                                                                                                  (coe
                                                                                                                     C_covk_380)
                                                                                                                  (MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Cover.d_covM'63'_2268
                                                                                                                     (coe
                                                                                                                        MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                                                        (coe
                                                                                                                           v0))
                                                                                                                     (coe
                                                                                                                        MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                                                                     (coe
                                                                                                                        d_V_22
                                                                                                                        (coe
                                                                                                                           v0)
                                                                                                                        (coe
                                                                                                                           v1)
                                                                                                                        (coe
                                                                                                                           v2)
                                                                                                                        (coe
                                                                                                                           v3))
                                                                                                                     (coe
                                                                                                                        MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956
                                                                                                                        (coe
                                                                                                                           MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                                                           (coe
                                                                                                                              v0))
                                                                                                                        (coe
                                                                                                                           MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                                                                        (coe
                                                                                                                           v1)
                                                                                                                        (coe
                                                                                                                           v2)
                                                                                                                        (coe
                                                                                                                           v3)
                                                                                                                        (coe
                                                                                                                           d_V_22
                                                                                                                           (coe
                                                                                                                              v0)
                                                                                                                           (coe
                                                                                                                              v1)
                                                                                                                           (coe
                                                                                                                              v2)
                                                                                                                           (coe
                                                                                                                              v3)))
                                                                                                                     (coe
                                                                                                                        v7)
                                                                                                                     (coe
                                                                                                                        v9)
                                                                                                                     (coe
                                                                                                                        v17)
                                                                                                                     (coe
                                                                                                                        v23)
                                                                                                                     (coe
                                                                                                                        v29)
                                                                                                                     (coe
                                                                                                                        v13))
                                                                                                           _ -> coe
                                                                                                                  v6
                                                                                                    _ -> coe
                                                                                                           v6
                                                                                             _ -> coe
                                                                                                    v6
                                                                                      _ -> coe v6
                                                                               _ -> coe v6
                                                                        _ -> coe v6
                                                                 _ -> coe v6
                                                          _ -> coe v6
                                                   _ -> coe v6
                                            _ -> coe v6
                                     _ -> coe v6
                              _ -> coe v6
                       _ -> coe v6
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104 v7 v8 v9 v14
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v15 v16 v17
                  -> case coe v15 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v18
                         -> case coe v18 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v19 v20
                                -> case coe v19 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v21
                                       -> case coe v21 of
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v22 v23
                                              -> case coe v22 of
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                                                     -> case coe v23 of
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v24 v25
                                                            -> case coe v24 of
                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v26
                                                                   -> case coe v25 of
                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
                                                                          -> case coe v17 of
                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v27
                                                                                 -> case coe v27 of
                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v28 v29
                                                                                        -> case coe
                                                                                                  v28 of
                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                                                                                               -> case coe
                                                                                                         v29 of
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v30 v31
                                                                                                      -> case coe
                                                                                                                v30 of
                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v32
                                                                                                             -> case coe
                                                                                                                       v31 of
                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
                                                                                                                    -> coe
                                                                                                                         MAlonzo.Code.Data.Maybe.Base.du_map_64
                                                                                                                         (coe
                                                                                                                            C_covkB_398)
                                                                                                                         (MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.CoverB.d_covMB'63'_2040
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                                                               (coe
                                                                                                                                  v0))
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                                                                            (coe
                                                                                                                               d_V_22
                                                                                                                               (coe
                                                                                                                                  v0)
                                                                                                                               (coe
                                                                                                                                  v1)
                                                                                                                               (coe
                                                                                                                                  v2)
                                                                                                                               (coe
                                                                                                                                  v3))
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                                                                  (coe
                                                                                                                                     v0))
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                                                                               (coe
                                                                                                                                  v1)
                                                                                                                               (coe
                                                                                                                                  v2)
                                                                                                                               (coe
                                                                                                                                  v3)
                                                                                                                               (coe
                                                                                                                                  d_V_22
                                                                                                                                  (coe
                                                                                                                                     v0)
                                                                                                                                  (coe
                                                                                                                                     v1)
                                                                                                                                  (coe
                                                                                                                                     v2)
                                                                                                                                  (coe
                                                                                                                                     v3)))
                                                                                                                            (coe
                                                                                                                               v7)
                                                                                                                            (coe
                                                                                                                               v9)
                                                                                                                            (coe
                                                                                                                               v20)
                                                                                                                            (coe
                                                                                                                               v26)
                                                                                                                            (coe
                                                                                                                               v32)
                                                                                                                            (coe
                                                                                                                               v14))
                                                                                                                  _ -> coe
                                                                                                                         v6
                                                                                                           _ -> coe
                                                                                                                  v6
                                                                                                    _ -> coe
                                                                                                           v6
                                                                                             _ -> coe
                                                                                                    v6
                                                                                      _ -> coe v6
                                                                               _ -> coe v6
                                                                        _ -> coe v6
                                                                 _ -> coe v6
                                                          _ -> coe v6
                                                   _ -> coe v6
                                            _ -> coe v6
                                     _ -> coe v6
                              _ -> coe v6
                       _ -> coe v6
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v6)
-- Once.LinCore.VCode.Passes.OpsKept._.MapArm
d_MapArm_428 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> ()
d_MapArm_428 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.MapArms
d_MapArms_432 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> ()
d_MapArms_432 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.mapArm?
d_mapArm'63'_440 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  Maybe MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_mapArm'63'_440 v0 v1 v2 v3 v4 v5
  = coe
      d_byA_454 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Sim.Base.WhichCall.du_arm'63'_788
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
         (coe v4) (coe v5))
-- Once.LinCore.VCode.Passes.OpsKept._._.byC
d_byC_448 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_byC_448 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v7 v8
        -> if coe v7
             then case coe v8 of
                    MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v9
                      -> coe
                           MAlonzo.Code.Data.Maybe.Base.du_map_64
                           (\ v10 ->
                              coe
                                MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                (coe
                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v9) (coe v10)))
                           (d_covK'63'_404
                              (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5))
                    _ -> MAlonzo.RTE.mazUnreachableError
             else coe
                    seq (coe v8) (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.OpsKept._._.byA
d_byA_454 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Maybe MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_byA_454 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v7
        -> coe
             du_byR_464 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe
                MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recOn_2618
                   (coe
                      MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                   (coe v4) (coe v5))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe v7)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.OpsKept._._._.byR
d_byR_464 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Base.WhichCall.T_ArmKey_568 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_byR_464 v0 v1 v2 v3 v4 v5 ~v6 v7
  = du_byR_464 v0 v1 v2 v3 v4 v5 v7
du_byR_464 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_byR_464 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v7 v8
        -> if coe v7
             then case coe v8 of
                    MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v9
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                           (coe
                              MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                              (coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 (coe v9)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             else coe
                    seq (coe v8)
                    (coe
                       d_byC_448 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                       (coe
                          MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listOn_2658
                             (coe
                                MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                             (coe v4) (coe v5))
                          (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.OpsKept._.allM
d_allM_476 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  () ->
  (AgdaAny -> ()) ->
  (AgdaAny -> Maybe AgdaAny) ->
  [AgdaAny] ->
  Maybe MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_allM_476 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_allM_476 v6 v7
du_allM_476 ::
  (AgdaAny -> Maybe AgdaAny) ->
  [AgdaAny] ->
  Maybe MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_allM_476 v0 v1
  = case coe v1 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72 (coe v0 v2)
             (coe
                (\ v4 ->
                   coe
                     MAlonzo.Code.Data.Maybe.Base.du_map_64
                     (coe MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v4)
                     (coe du_allM_476 (coe v0) (coe v3))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.OpsKept._.mapArms?
d_mapArms'63'_490 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_mapArms'63'_490 v0 v1 v2 v3
  = coe
      du_allM_476
      (coe
         (\ v4 ->
            d_mapArm'63'_440
              (coe v0) (coe v1) (coe v2) (coe v3)
              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v4))
              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v4))))
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432
         (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)))
-- Once.LinCore.VCode.Passes.OpsKept._.oneM
d_oneM_504 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Base.WhichCall.T_ArmKey_568 ->
  Integer -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_oneM_504 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v8
        -> coe
             (\ v9 ->
                coe
                  du_one_316 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                  (coe v8) (coe v7))
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v8
        -> case coe v8 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
               -> case coe v10 of
                    C_covk_380 v18
                      -> case coe v4 of
                           MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v19 v20 v21
                             -> case coe v19 of
                                  MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v22
                                    -> case coe v20 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v23
                                           -> case coe v23 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v24 v25
                                                  -> case coe v25 of
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v26 v27
                                                         -> case coe v26 of
                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v28
                                                                -> case coe v21 of
                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v29
                                                                       -> case coe v29 of
                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v30 v31
                                                                              -> case coe v31 of
                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v32 v33
                                                                                     -> case coe
                                                                                               v32 of
                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v34
                                                                                            -> case coe
                                                                                                      v5 of
                                                                                                 MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092 v35 v36 v37 v41
                                                                                                   -> coe
                                                                                                        (\ v42
                                                                                                           v43
                                                                                                           v44 ->
                                                                                                           coe
                                                                                                             MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Ops.du_map'45'arm_1986
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                                                (coe
                                                                                                                   v0))
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                                                             (coe
                                                                                                                v0)
                                                                                                             (coe
                                                                                                                d_V_22
                                                                                                                (coe
                                                                                                                   v0)
                                                                                                                (coe
                                                                                                                   v1)
                                                                                                                (coe
                                                                                                                   v2)
                                                                                                                (coe
                                                                                                                   v3))
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                                                   (coe
                                                                                                                      v0))
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                                                                (coe
                                                                                                                   v1)
                                                                                                                (coe
                                                                                                                   v2)
                                                                                                                (coe
                                                                                                                   v3)
                                                                                                                (coe
                                                                                                                   d_V_22
                                                                                                                   (coe
                                                                                                                      v0)
                                                                                                                   (coe
                                                                                                                      v1)
                                                                                                                   (coe
                                                                                                                      v2)
                                                                                                                   (coe
                                                                                                                      v3)))
                                                                                                             (\ v45 ->
                                                                                                                coe
                                                                                                                  MAlonzo.Code.Once.LinCore.Image.Universe.du_blocks'45'in_6996
                                                                                                                  (coe
                                                                                                                     MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                                                     (coe
                                                                                                                        v0))
                                                                                                                  (coe
                                                                                                                     MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                                                                  (coe
                                                                                                                     v1)
                                                                                                                  (coe
                                                                                                                     v2)
                                                                                                                  (coe
                                                                                                                     v3)
                                                                                                                  (coe
                                                                                                                     d_V_22
                                                                                                                     (coe
                                                                                                                        v0)
                                                                                                                     (coe
                                                                                                                        v1)
                                                                                                                     (coe
                                                                                                                        v2)
                                                                                                                     (coe
                                                                                                                        v3)))
                                                                                                             (coe
                                                                                                                v35)
                                                                                                             (coe
                                                                                                                v37)
                                                                                                             (coe
                                                                                                                v22)
                                                                                                             (coe
                                                                                                                v28)
                                                                                                             (coe
                                                                                                                v34)
                                                                                                             (coe
                                                                                                                v41)
                                                                                                             (coe
                                                                                                                v18)
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                                                                (coe
                                                                                                                   v7)))
                                                                                                 _ -> MAlonzo.RTE.mazUnreachableError
                                                                                          _ -> MAlonzo.RTE.mazUnreachableError
                                                                                   _ -> MAlonzo.RTE.mazUnreachableError
                                                                            _ -> MAlonzo.RTE.mazUnreachableError
                                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    C_covkB_398 v19
                      -> case coe v4 of
                           MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v20 v21 v22
                             -> case coe v20 of
                                  MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v23
                                    -> case coe v23 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v24 v25
                                           -> case coe v24 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v26
                                                  -> case coe v26 of
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v27 v28
                                                         -> case coe v28 of
                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v29 v30
                                                                -> case coe v29 of
                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v31
                                                                       -> case coe v22 of
                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v32
                                                                              -> case coe v32 of
                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v33 v34
                                                                                     -> case coe
                                                                                               v34 of
                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v35 v36
                                                                                            -> case coe
                                                                                                      v35 of
                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v37
                                                                                                   -> case coe
                                                                                                             v5 of
                                                                                                        MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104 v38 v39 v40 v45
                                                                                                          -> coe
                                                                                                               (\ v46
                                                                                                                  v47
                                                                                                                  v48 ->
                                                                                                                  coe
                                                                                                                    MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Ops.du_map'45'armB_2060
                                                                                                                    (coe
                                                                                                                       MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                                                       (coe
                                                                                                                          v0))
                                                                                                                    (coe
                                                                                                                       MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                                                                    (coe
                                                                                                                       v0)
                                                                                                                    (coe
                                                                                                                       d_V_22
                                                                                                                       (coe
                                                                                                                          v0)
                                                                                                                       (coe
                                                                                                                          v1)
                                                                                                                       (coe
                                                                                                                          v2)
                                                                                                                       (coe
                                                                                                                          v3))
                                                                                                                    (coe
                                                                                                                       MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956
                                                                                                                       (coe
                                                                                                                          MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                                                          (coe
                                                                                                                             v0))
                                                                                                                       (coe
                                                                                                                          MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                                                                       (coe
                                                                                                                          v1)
                                                                                                                       (coe
                                                                                                                          v2)
                                                                                                                       (coe
                                                                                                                          v3)
                                                                                                                       (coe
                                                                                                                          d_V_22
                                                                                                                          (coe
                                                                                                                             v0)
                                                                                                                          (coe
                                                                                                                             v1)
                                                                                                                          (coe
                                                                                                                             v2)
                                                                                                                          (coe
                                                                                                                             v3)))
                                                                                                                    (\ v49 ->
                                                                                                                       coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Image.Universe.du_blocks'45'in_6996
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                                                            (coe
                                                                                                                               v0))
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                                                                         (coe
                                                                                                                            v1)
                                                                                                                         (coe
                                                                                                                            v2)
                                                                                                                         (coe
                                                                                                                            v3)
                                                                                                                         (coe
                                                                                                                            d_V_22
                                                                                                                            (coe
                                                                                                                               v0)
                                                                                                                            (coe
                                                                                                                               v1)
                                                                                                                            (coe
                                                                                                                               v2)
                                                                                                                            (coe
                                                                                                                               v3)))
                                                                                                                    (coe
                                                                                                                       v38)
                                                                                                                    (coe
                                                                                                                       v40)
                                                                                                                    (coe
                                                                                                                       v25)
                                                                                                                    (coe
                                                                                                                       v31)
                                                                                                                    (coe
                                                                                                                       v37)
                                                                                                                    (coe
                                                                                                                       v45)
                                                                                                                    (coe
                                                                                                                       v19)
                                                                                                                    (coe
                                                                                                                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                                                                       (coe
                                                                                                                          v7)))
                                                                                                        _ -> MAlonzo.RTE.mazUnreachableError
                                                                                                 _ -> MAlonzo.RTE.mazUnreachableError
                                                                                          _ -> MAlonzo.RTE.mazUnreachableError
                                                                                   _ -> MAlonzo.RTE.mazUnreachableError
                                                                            _ -> MAlonzo.RTE.mazUnreachableError
                                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.OpsKept._.goM
d_goM_570 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_goM_570 v0 v1 v2 v3 v4 v5 v6
  = case coe v4 of
      []
        -> coe
             seq (coe v5)
             (coe
                seq (coe v6)
                (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50))
      (:) v7 v8
        -> case coe v7 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
               -> case coe v5 of
                    MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v13 v14
                      -> case coe v6 of
                           MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v17 v18
                             -> coe
                                  MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                                  (d_oneM_504
                                     (coe v0) (coe v1) (coe v2) (coe v3) (coe v9) (coe v10)
                                     (coe v13) (coe v17))
                                  (d_goM_570
                                     (coe v0) (coe v1) (coe v2) (coe v3) (coe v8) (coe v14)
                                     (coe v18))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.OpsKept._.map-ops
d_map'45'ops_586 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_map'45'ops_586 v0 v1 v2 v3 v4
  = coe
      d_goM_570 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432
         (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)))
      (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_algs'45'all_6960
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
         (coe v2) (coe v3) (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)))
-- Once.LinCore.VCode.Passes.OpsKept._.AccC
d_AccC_590 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> ()
d_AccC_590 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.accC?
d_accC'63'_592 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_accC'63'_592 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Walk.CoverFacts.du_allM_2742
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Walk.CoverFacts.du_cov'63'_2718
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
         (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3))
         (coe
            MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956
            (coe
               MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
            (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
            (coe v2) (coe v3)
            (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3))))
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432
         (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)))
-- Once.LinCore.VCode.Passes.OpsKept._.acc-ops
d_acc'45'ops_594 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_acc'45'ops_594 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.List.Relation.Unary.All.du_tabulate_266
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432
         (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)))
      (\ v5 v6 v7 ->
         coe
           MAlonzo.Code.Once.LinCore.VCode.Arm.Walk.Ops.du_acc'45'ops_2638
           (coe
              MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
           (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v0)
           (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3))
           (coe
              MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956
              (coe
                 MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
              (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
              (coe v2) (coe v3) (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)))
           (\ v8 ->
              coe
                MAlonzo.Code.Once.LinCore.Image.Universe.du_blocks'45'in_6996
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
                (coe v2) (coe v3) (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)))
           (coe v5) (coe v6)
           (coe
              MAlonzo.Code.Data.List.Relation.Unary.All.du_lookup_436
              (coe
                 MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432
                 (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)))
              v4 v6))
-- Once.LinCore.VCode.Passes.OpsKept.ops-narrow
d_ops'45'narrow_612 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ops'45'narrow_612 v0 v1 v2 v3 ~v4 ~v5 ~v6 v7 v8
  = du_ops'45'narrow_612 v0 v1 v2 v3 v7 v8
du_ops'45'narrow_612 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ops'45'narrow_612 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Image.ProgramOps.du_ops'45'at_2354
      (coe
         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
      (coe MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'ffi_230 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v0)
      (coe v1) (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
         (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3))
      (coe d_map'45'ops_586 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
      (coe d_acc'45'ops_594 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5))
