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

module MAlonzo.Code.Once.LinCore.VCode.Compile.While where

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
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite
import qualified MAlonzo.Code.Once.LinCore.Image.Configurations
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.While._.VCode
d_VCode_16 a0 a1 a2 = ()
-- Once.LinCore.VCode.Compile.While._.VIns
d_VIns_18 a0 a1 a2 = ()
-- Once.LinCore.VCode.Compile.While._.Defs
d_Defs_152 a0 a1 a2 = ()
-- Once.LinCore.VCode.Compile.While._.LTy
d_LTy_184 a0 a1 = ()
-- Once.LinCore.VCode.Compile.While._.Tm
d_Tm_214 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Compile.While._.Sh
d_Sh_886 a0 a1 = ()
-- Once.LinCore.VCode.Compile.While._.Sh.env
d_env_892 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_env_892 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Configurations.d_env_962 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Sh.ops
d_ops_894 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_ops_894 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Configurations.d_ops_964 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Codeᴵ
d_Code'7477'_908 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Compile.While._.Insᴵ
d_Ins'7477'_910 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Compile.While._.Univ
d_Univ_1276 a0 a1 = ()
-- Once.LinCore.VCode.Compile.While._.In.CIn
d_CIn_1490 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 -> ()
d_CIn_1490 = erased
-- Once.LinCore.VCode.Compile.While._.Univ.cts
d_cts_1718 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_cts_1718 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_cts_3144 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Univ.cts⊆
d_cts'8838'_1720 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_cts'8838'_1720 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_cts'8838'_3148 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Univ.keys
d_keys_1722 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_keys_1722 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_keys_3134 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Univ.lct
d_lct_1724 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_lct_1724 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_lct_3154 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Univ.nus
d_nus_1726 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nus_1726 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_nus_3138 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Univ.obs
d_obs_1728 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_obs_1728 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_obs_3140 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Univ.ops
d_ops_1730 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682]
d_ops_1730 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_ops_3142 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Univ.tys
d_tys_1732 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_tys_1732 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_tys_3136 (coe v0)
-- Once.LinCore.VCode.Compile.While._.Univ.tys-cl
d_tys'45'cl_1734 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_tys'45'cl_1734 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_tys'45'cl_3152 (coe v0)
-- Once.LinCore.VCode.Compile.While.Pre
d_Pre_1736 a0 a1 a2 a3 = ()
data T_Pre_1736
  = C_'91''93'_1740 |
    C__'8759'__1748 MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956
                    MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 T_Pre_1736
-- Once.LinCore.VCode.Compile.While.rollI
d_rollI_1754 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 -> Integer
d_rollI_1754 ~v0 ~v1 v2 v3 v4 = du_rollI_1754 v2 v3 v4
du_rollI_1754 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 -> Integer
du_rollI_1754 v0 v1 v2
  = let v3 = 2 :: Integer in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C_unpair_1280
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v8 v9
                  -> case coe v9 of
                       (:) v10 v11
                         -> case coe v10 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                                -> case coe v1 of
                                     MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v14 v15
                                       -> case coe v15 of
                                            (:) v16 v17
                                              -> case coe v17 of
                                                   (:) v18 v19 -> coe (0 :: Integer)
                                                   _ -> coe v3
                                            _ -> coe v3
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              _ -> coe v3
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_pair_1290
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v8 v9
                  -> case coe v9 of
                       (:) v10 v11
                         -> case coe v11 of
                              (:) v12 v13
                                -> case coe v1 of
                                     MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v14 v15
                                       -> case coe v15 of
                                            (:) v16 v17
                                              -> case coe v16 of
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v18 v19
                                                     -> coe (0 :: Integer)
                                                   _ -> coe v3
                                            _ -> coe v3
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              _ -> coe v3
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_swap_1300
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v8 v9
                  -> case coe v9 of
                       (:) v10 v11
                         -> case coe v11 of
                              (:) v12 v13
                                -> case coe v1 of
                                     MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v14 v15
                                       -> case coe v15 of
                                            (:) v16 v17
                                              -> case coe v17 of
                                                   (:) v18 v19 -> coe (0 :: Integer)
                                                   _ -> coe v3
                                            _ -> coe v3
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              _ -> coe v3
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_unit_1306
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v6 v7
                  -> case coe v7 of
                       (:) v8 v9 -> coe (0 :: Integer)
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_prim_1320 v4 v5 v10
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v11 v12
                  -> case coe v12 of
                       (:) v13 v14
                         -> case coe v1 of
                              MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v15 v16
                                -> case coe v16 of
                                     (:) v17 v18
                                       -> let v19 = 0 :: Integer in
                                          coe
                                            (case coe v10 of
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_lzero_964
                                                 -> coe (2 :: Integer)
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_lIn_980
                                                 -> case coe v17 of
                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v22
                                                        -> coe (1 :: Integer)
                                                      _ -> coe v19
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_lclo_1020 v20 v21 v22 v23 v24 v25 v26 v28
                                                 -> coe (2 :: Integer)
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_llam_1120 v25 v26
                                                 -> case coe v17 of
                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v27 v28 v29 v30
                                                        -> coe (2 :: Integer)
                                                      _ -> coe v19
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v25 v26
                                                 -> case coe v17 of
                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v27 v28 v29 v30
                                                        -> coe (2 :: Integer)
                                                      _ -> coe v19
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v25 v26
                                                 -> case coe v17 of
                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v27 v28 v29 v30
                                                        -> coe (2 :: Integer)
                                                      _ -> coe v19
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_lout_1190
                                                 -> case coe v13 of
                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 v22
                                                        -> coe (2 :: Integer)
                                                      _ -> coe v19
                                               _ -> coe v19)
                                     _ -> coe v3
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_untag_1332
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v9 v10
                  -> case coe v10 of
                       (:) v11 v12
                         -> case coe v11 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                                -> case coe v13 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v15 v16
                                       -> case coe v1 of
                                            MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v17 v18
                                              -> case coe v18 of
                                                   (:) v19 v20
                                                     -> case coe v19 of
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v21 v22
                                                            -> coe (0 :: Integer)
                                                          _ -> coe v3
                                                   _ -> coe v3
                                            _ -> MAlonzo.RTE.mazUnreachableError
                                     _ -> coe v3
                              _ -> coe v3
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_elend_1364
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v9 v10
                  -> case coe v9 of
                       (:) v11 v12
                         -> case coe v10 of
                              (:) v13 v14
                                -> case coe v13 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                                       -> case coe v1 of
                                            MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v17 v18
                                              -> case coe v17 of
                                                   (:) v19 v20
                                                     -> case coe v19 of
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v21 v22
                                                            -> case coe v20 of
                                                                 (:) v23 v24
                                                                   -> case coe v18 of
                                                                        (:) v25 v26
                                                                          -> coe (0 :: Integer)
                                                                        _ -> coe v3
                                                                 _ -> coe v3
                                                          _ -> coe v3
                                                   _ -> coe v3
                                            _ -> MAlonzo.RTE.mazUnreachableError
                                     _ -> coe v3
                              _ -> coe v3
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_eunlend_1376
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v9 v10
                  -> case coe v9 of
                       (:) v11 v12
                         -> case coe v11 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                                -> case coe v12 of
                                     (:) v15 v16
                                       -> case coe v10 of
                                            (:) v17 v18
                                              -> case coe v1 of
                                                   MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v19 v20
                                                     -> case coe v19 of
                                                          (:) v21 v22
                                                            -> case coe v20 of
                                                                 (:) v23 v24
                                                                   -> case coe v23 of
                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v25 v26
                                                                          -> coe (0 :: Integer)
                                                                        _ -> coe v3
                                                                 _ -> coe v3
                                                          _ -> coe v3
                                                   _ -> MAlonzo.RTE.mazUnreachableError
                                            _ -> coe v3
                                     _ -> coe v3
                              _ -> coe v3
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_elift_1382
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v6 v7
                  -> case coe v6 of
                       (:) v8 v9 -> coe (0 :: Integer)
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_efst_1392
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v8 v9
                  -> case coe v8 of
                       (:) v10 v11
                         -> case coe v10 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                                -> case coe v1 of
                                     MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v14 v15
                                       -> case coe v14 of
                                            (:) v16 v17
                                              -> case coe v17 of
                                                   (:) v18 v19
                                                     -> case coe v18 of
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v20 v21
                                                            -> coe (0 :: Integer)
                                                          _ -> coe v3
                                                   _ -> coe v3
                                            _ -> coe v3
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              _ -> coe v3
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_esnd_1402
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v8 v9
                  -> case coe v8 of
                       (:) v10 v11
                         -> case coe v10 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                                -> case coe v1 of
                                     MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v14 v15
                                       -> case coe v14 of
                                            (:) v16 v17
                                              -> case coe v17 of
                                                   (:) v18 v19
                                                     -> case coe v18 of
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v20 v21
                                                            -> coe (0 :: Integer)
                                                          _ -> coe v3
                                                   _ -> coe v3
                                            _ -> coe v3
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              _ -> coe v3
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_epop_1436
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v7 v8
                  -> case coe v7 of
                       (:) v9 v10 -> coe (0 :: Integer)
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_eword_1444
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v7 v8
                  -> case coe v7 of
                       (:) v9 v10
                         -> case coe v9 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v11
                                -> case coe v8 of
                                     (:) v12 v13
                                       -> case coe v1 of
                                            MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v14 v15
                                              -> case coe v14 of
                                                   (:) v16 v17
                                                     -> case coe v16 of
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v18
                                                            -> case coe v15 of
                                                                 (:) v19 v20 -> coe (0 :: Integer)
                                                                 _ -> coe v3
                                                          _ -> coe v3
                                                   _ -> coe v3
                                            _ -> MAlonzo.RTE.mazUnreachableError
                                     _ -> coe v3
                              _ -> coe v3
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_call_1464 v4 v5 v7
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v8 v9
                  -> case coe v9 of
                       (:) v10 v11
                         -> case coe v1 of
                              MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v12 v13
                                -> case coe v13 of
                                     (:) v14 v15
                                       -> case coe v7 of
                                            MAlonzo.Code.Once.LinCore.Image.Machine.C_kcopy_1116
                                              -> case coe v4 of
                                                   MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v17 v18 v19
                                                     -> case coe v17 of
                                                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v20
                                                            -> coe
                                                                 MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_wordsOnly_1144
                                                                    (coe v20))
                                                                 (coe (0 :: Integer))
                                                                 (coe (2 :: Integer))
                                                          _ -> coe v3
                                                   _ -> MAlonzo.RTE.mazUnreachableError
                                            MAlonzo.Code.Once.LinCore.Image.Machine.C_kfree_1120
                                              -> case coe v4 of
                                                   MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v17 v18 v19
                                                     -> coe
                                                          MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                                          (coe
                                                             MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_wordsOnly_1144
                                                             (coe v18))
                                                          (coe (0 :: Integer)) (coe (2 :: Integer))
                                                   _ -> MAlonzo.RTE.mazUnreachableError
                                            _ -> coe v3
                                     _ -> coe v3
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v3)
-- Once.LinCore.VCode.Compile.While.rollC
d_rollC_1800 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  Integer
d_rollC_1800 ~v0 ~v1 v2 ~v3 v4 = du_rollC_1800 v2 v4
du_rollC_1800 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  Integer
du_rollC_1800 v0 v1
  = let v2 = 2 :: Integer in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C_end_1694
           -> coe (0 :: Integer)
         MAlonzo.Code.Once.LinCore.Image.Machine.C__'10814'__1702 v4 v6 v7
           -> coe
                addInt (coe du_rollC_1800 (coe v4) (coe v7))
                (coe du_rollI_1754 (coe v0) (coe v4) (coe v6))
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.While.oneRoll
d_oneRoll_1812 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 -> Bool
d_oneRoll_1812 ~v0 ~v1 v2 ~v3 v4 = du_oneRoll_1812 v2 v4
du_oneRoll_1812 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 -> Bool
du_oneRoll_1812 v0 v1
  = coe
      eqInt (coe du_rollC_1800 (coe v0) (coe v1)) (coe (1 :: Integer))
-- Once.LinCore.VCode.Compile.While.allocsK
d_allocsK_1816 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_allocsK_1816 ~v0 ~v1 v2 = du_allocsK_1816 v2
du_allocsK_1816 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_allocsK_1816 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
           -> let v4 = coe du_allocsK_1816 (coe v3) in
              coe
                (case coe v2 of
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v5 v6
                     -> coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5) (coe v6))
                          (coe du_allocsK_1816 (coe v3))
                   _ -> coe v4)
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.While.freesK
d_freesK_1828 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_freesK_1828 ~v0 ~v1 v2 = du_freesK_1828 v2
du_freesK_1828 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_freesK_1828 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
           -> let v4 = coe du_freesK_1828 (coe v3) in
              coe
                (case coe v2 of
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v5 v6
                     -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v5 v6 v7
                     -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v5 v6 v7 v8
                     -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v5 v6 v7
                     -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v5 v6 v7
                     -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                   _ -> coe v4)
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.While.defsK
d_defsK_1874 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_defsK_1874 ~v0 ~v1 v2 = du_defsK_1874 v2
du_defsK_1874 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_defsK_1874 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
           -> coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_366 (coe v2))
                (coe du_defsK_1874 (coe v3))
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.While.renTo
d_renTo_1882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [Integer] -> [Integer] -> Integer -> Integer
d_renTo_1882 ~v0 ~v1 v2 v3 v4 = du_renTo_1882 v2 v3 v4
du_renTo_1882 :: [Integer] -> [Integer] -> Integer -> Integer
du_renTo_1882 v0 v1 v2
  = case coe v0 of
      (:) v3 v4
        -> case coe v1 of
             (:) v5 v6
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v2) (coe v3)) (coe v5)
                    (coe du_renTo_1882 (coe v4) (coe v6) (coe v2))
             _ -> coe v2
      _ -> coe v2
-- Once.LinCore.VCode.Compile.While.popK
d_popK_1900 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_popK_1900 ~v0 ~v1 v2 v3 = du_popK_1900 v2 v3
du_popK_1900 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_popK_1900 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> let v4
                 = coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
                     (coe du_popK_1900 (coe v0) (coe v3)) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v5 v6
                  -> coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_renK_560
                       (coe
                          (\ v7 ->
                             coe
                               MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                               (coe eqInt (coe v7) (coe v5)) (coe v0) (coe v7)))
                       (coe v3)
                _ -> coe v4)
      _ -> coe v1
-- Once.LinCore.VCode.Compile.While.bumpK
d_bumpK_1922 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_bumpK_1922 ~v0 ~v1 v2 v3 v4 = du_bumpK_1922 v2 v3 v4
du_bumpK_1922 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_bumpK_1922 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
        -> let v5
                 = coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v3)
                     (coe du_bumpK_1922 (coe v0) (coe v1) (coe v4)) in
           coe
             (case coe v3 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v6 v7
                  -> coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbump_162 (coe v6)
                          (coe v7))
                       (coe du_bumpK_1922 (coe v0) (coe v1) (coe v4))
                _ -> coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v3) (coe v0)) (coe v1) (coe v3))
             (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v3 v4 v5 v6 v7
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v3)
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v4) (coe v0)) (coe v1) (coe v4))
             (coe v5)
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v6) (coe v0)) (coe v1) (coe v6))
             (coe v7)
      _ -> coe v2
-- Once.LinCore.VCode.Compile.While._▹_
d__'9657'__1976 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  T_Pre_1736 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
d__'9657'__1976 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du__'9657'__1976 v5 v6
du__'9657'__1976 ::
  T_Pre_1736 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
du__'9657'__1976 v0 v1
  = case coe v0 of
      C_'91''93'_1740 -> coe v1
      C__'8759'__1748 v3 v5 v6
        -> coe
             MAlonzo.Code.Once.LinCore.Image.Machine.C__'10814'__1702 v3 v5
             (coe du__'9657'__1976 (coe v6) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.Pops
d_Pops_1986 a0 a1 a2 a3 = ()
data T_Pops_1986 = C_p0_1990 | C_p1_1998 T_Pops_1986
-- Once.LinCore.VCode.Compile.While.popsC
d_popsC_2006 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  T_Pops_1986 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
d_popsC_2006 ~v0 ~v1 v2 ~v3 v4 v5 = du_popsC_2006 v2 v4 v5
du_popsC_2006 ::
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  T_Pops_1986 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
du_popsC_2006 v0 v1 v2
  = case coe v2 of
      C_p0_1990 -> coe MAlonzo.Code.Once.LinCore.Image.Machine.C_end_1694
      C_p1_1998 v6
        -> case coe v0 of
             (:) v7 v8
               -> coe
                    MAlonzo.Code.Once.LinCore.Image.Machine.C__'10814'__1702
                    (coe
                       MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966
                       (coe v8) (coe v1))
                    (coe MAlonzo.Code.Once.LinCore.Image.Machine.C_epop_1436)
                    (coe du_popsC_2006 (coe v8) (coe v1) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.RoundV
d_RoundV_2014 a0 a1 a2 a3 a4 = ()
data T_RoundV_2014
  = C_rnd_2034 [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
               MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
               MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
               [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] T_Pre_1736
               MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
               MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 |
    C_rno_2038
-- Once.LinCore.VCode.Compile.While.consR
d_consR_2050 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_RoundV_2014 -> T_RoundV_2014
d_consR_2050 ~v0 ~v1 ~v2 v3 ~v4 v5 ~v6 v7 = du_consR_2050 v3 v5 v7
du_consR_2050 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 ->
  T_RoundV_2014 -> T_RoundV_2014
du_consR_2050 v0 v1 v2
  = case coe v2 of
      C_rnd_2034 v3 v4 v5 v6 v7 v8 v9
        -> coe
             C_rnd_2034 (coe v3) (coe v4) (coe v5) (coe v6)
             (coe C__'8759'__1748 v0 v1 v7) (coe v8) (coe v9)
      C_rno_2038 -> coe C_rno_2038
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.roundV
d_roundV_2068 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_RoundV_2014
d_roundV_2068 ~v0 ~v1 v2 ~v3 v4 = du_roundV_2068 v2 v4
du_roundV_2068 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_RoundV_2014
du_roundV_2068 v0 v1
  = let v2 = coe C_rno_2038 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C__'10814'__1702 v4 v6 v7
           -> coe
                du_consR_2050 (coe v4) (coe v6)
                (coe du_roundV_2068 (coe v4) (coe v7))
         MAlonzo.Code.Once.LinCore.Image.Machine.C_case_1714 v8 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v10 v11
                  -> case coe v11 of
                       (:) v12 v13
                         -> case coe v12 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v14 v15
                                -> coe
                                     C_rnd_2034 (coe v10) (coe v14) (coe v15) (coe v13)
                                     (coe C_'91''93'_1740) (coe v8) (coe v9)
                              _ -> coe v2
                       _ -> coe v2
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.While.PopsV
d_PopsV_2086 a0 a1 a2 a3 a4 a5 = ()
data T_PopsV_2086 = C_pv_2096 T_Pops_1986 | C_pvn_2102
-- Once.LinCore.VCode.Compile.While.consP
d_consP_2114 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_PopsV_2086 -> T_PopsV_2086
d_consP_2114 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_consP_2114 v7
du_consP_2114 :: T_PopsV_2086 -> T_PopsV_2086
du_consP_2114 v0
  = case coe v0 of
      C_pv_2096 v2 -> coe C_pv_2096 (coe C_p1_1998 v2)
      C_pvn_2102 -> coe C_pvn_2102
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.popsV
d_popsV_2126 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_PopsV_2086
d_popsV_2126 ~v0 ~v1 v2 ~v3 ~v4 v5 = du_popsV_2126 v2 v5
du_popsV_2126 ::
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_PopsV_2086
du_popsV_2126 v0 v1
  = let v2 = coe C_pvn_2102 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C_end_1694
           -> coe C_pv_2096 (coe C_p0_1990)
         MAlonzo.Code.Once.LinCore.Image.Machine.C__'10814'__1702 v4 v6 v7
           -> case coe v6 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_epop_1436
                  -> case coe v0 of
                       (:) v11 v12
                         -> coe du_consP_2114 (coe du_popsV_2126 (coe v12) (coe v7))
                       _ -> coe v2
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.While.ArmV
d_ArmV_2136 a0 a1 a2 a3 a4 = ()
data T_ArmV_2136
  = C_aout_2158 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730
                MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570
                [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] T_Pre_1736
                T_Pops_1986 |
    C_around_2178 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730
                  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570
                  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] T_Pre_1736
                  T_Pops_1986 |
    C_ano_2184
-- Once.LinCore.VCode.Compile.While.consA
d_consA_2196 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_ArmV_2136 -> T_ArmV_2136
d_consA_2196 ~v0 ~v1 ~v2 v3 ~v4 v5 ~v6 v7 = du_consA_2196 v3 v5 v7
du_consA_2196 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 ->
  T_ArmV_2136 -> T_ArmV_2136
du_consA_2196 v0 v1 v2
  = case coe v2 of
      C_aout_2158 v3 v4 v5 v10 v11
        -> coe C_aout_2158 v3 v4 v5 (coe C__'8759'__1748 v0 v1 v10) v11
      C_around_2178 v3 v4 v5 v10 v11
        -> coe C_around_2178 v3 v4 v5 (coe C__'8759'__1748 v0 v1 v10) v11
      C_ano_2184 -> coe C_ano_2184
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.armV
d_armV_2218 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_ArmV_2136
d_armV_2218 v0 v1 v2 v3 v4
  = let v5 = coe C_ano_2184 in
    coe
      (case coe v4 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C__'10814'__1702 v7 v9 v10
           -> coe
                d_armI_2230 (coe v0) (coe v1) (coe v2) (coe v7) (coe v3) (coe v9)
                (coe v10)
         _ -> coe v5)
-- Once.LinCore.VCode.Compile.While.armI
d_armI_2230 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_ArmV_2136
d_armI_2230 v0 v1 v2 v3 v4 v5 v6
  = let v7
          = coe
              du_consA_2196 (coe v3) (coe v5)
              (coe d_armV_2218 (coe v0) (coe v1) (coe v3) (coe v4) (coe v6)) in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C_prim_1320 v8 v9 v14
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v15 v16
                  -> case coe v16 of
                       (:) v17 v18
                         -> case coe v3 of
                              MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v19 v20
                                -> case coe v20 of
                                     (:) v21 v22
                                       -> case coe v14 of
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940
                                              -> case coe v21 of
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v26 v27
                                                     -> coe
                                                          du_outP_2248 (coe v8) (coe v9) (coe v15)
                                                          (coe v17) (coe v27) (coe v18)
                                                          (coe du_popsV_2126 (coe v15) (coe v6))
                                                          (coe
                                                             d_armV_2218 (coe v0) (coe v1)
                                                             (coe
                                                                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966
                                                                (coe v15)
                                                                (coe
                                                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                   (coe
                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                      (coe v17) (coe v27))
                                                                   (coe v18)))
                                                             (coe v4) (coe v6))
                                                   _ -> coe v7
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948
                                              -> case coe v21 of
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v26 v27
                                                     -> coe
                                                          du_roundP_2266 (coe v8) (coe v9) (coe v15)
                                                          (coe v26) (coe v17) (coe v18)
                                                          (coe du_popsV_2126 (coe v15) (coe v6))
                                                          (coe
                                                             d_armV_2218 (coe v0) (coe v1)
                                                             (coe
                                                                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966
                                                                (coe v15)
                                                                (coe
                                                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                   (coe
                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                      (coe v26) (coe v17))
                                                                   (coe v18)))
                                                             (coe v4) (coe v6))
                                                   _ -> coe v7
                                            _ -> coe v7
                                     _ -> coe v7
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> coe v7
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v7)
-- Once.LinCore.VCode.Compile.While.outP
d_outP_2248 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_PopsV_2086 -> T_ArmV_2136 -> T_ArmV_2136
d_outP_2248 ~v0 ~v1 v2 v3 v4 v5 v6 v7 ~v8 ~v9 v10 v11
  = du_outP_2248 v2 v3 v4 v5 v6 v7 v10 v11
du_outP_2248 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  T_PopsV_2086 -> T_ArmV_2136 -> T_ArmV_2136
du_outP_2248 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      C_pv_2096 v9 -> coe C_aout_2158 v0 v1 v2 (coe C_'91''93'_1740) v9
      C_pvn_2102
        -> coe
             du_consA_2196
             (coe
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966
                (coe v2)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v3)
                      (coe v4))
                   (coe v5)))
             (coe
                MAlonzo.Code.Once.LinCore.Image.Machine.C_prim_1320 v0 v1
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940))
             (coe v7)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.roundP
d_roundP_2266 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_PopsV_2086 -> T_ArmV_2136 -> T_ArmV_2136
d_roundP_2266 ~v0 ~v1 v2 v3 v4 v5 v6 v7 ~v8 ~v9 v10 v11
  = du_roundP_2266 v2 v3 v4 v5 v6 v7 v10 v11
du_roundP_2266 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  T_PopsV_2086 -> T_ArmV_2136 -> T_ArmV_2136
du_roundP_2266 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      C_pv_2096 v9 -> coe C_around_2178 v0 v1 v2 (coe C_'91''93'_1740) v9
      C_pvn_2102
        -> coe
             du_consA_2196
             (coe
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966
                (coe v2)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v3)
                      (coe v4))
                   (coe v5)))
             (coe
                MAlonzo.Code.Once.LinCore.Image.Machine.C_prim_1320 v0 v1
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948))
             (coe v7)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.Cov._.CIn
d_CIn_2322 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 -> ()
d_CIn_2322 = erased
-- Once.LinCore.VCode.Compile.While.Cov.cinPre
d_cinPre_2482 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  T_Pre_1736 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cinPre_2482 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8
  = du_cinPre_2482 v6 v8
du_cinPre_2482 ::
  T_Pre_1736 -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cinPre_2482 v0 v1
  = case coe v0 of
      C_'91''93'_1740
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) (coe v1)
      C__'8759'__1748 v3 v5 v6
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v7)
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe du_cinPre_2482 (coe v6) (coe v8))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe du_cinPre_2482 (coe v6) (coe v8)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.Cov.cinPops
d_cinPops_2504 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  T_Pops_1986 -> AgdaAny
d_cinPops_2504 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 = du_cinPops_2504 v3 v6
du_cinPops_2504 ::
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  T_Pops_1986 -> AgdaAny
du_cinPops_2504 v0 v1
  = case coe v1 of
      C_p0_1990 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      C_p1_1998 v5
        -> case coe v0 of
             (:) v6 v7
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe du_cinPops_2504 (coe v7) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.While.Cov.cinArm
d_cinArm_2522 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  T_Pre_1736 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  AgdaAny -> AgdaAny -> AgdaAny
d_cinArm_2522 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9 v10 v11
  = du_cinArm_2522 v7 v10 v11
du_cinArm_2522 :: T_Pre_1736 -> AgdaAny -> AgdaAny -> AgdaAny
du_cinArm_2522 v0 v1 v2
  = case coe v0 of
      C_'91''93'_1740 -> coe v2
      C__'8759'__1748 v4 v6 v7
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v8)
                    (coe du_cinArm_2522 (coe v7) (coe v9) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
